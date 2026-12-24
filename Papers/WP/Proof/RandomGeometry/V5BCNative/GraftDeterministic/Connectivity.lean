import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.ChainMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.Connectivity
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CutLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueNormal

/-! The real patch and each real child are connected by the actual pairings. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath RootForestEdges RootForestGeometry
open SideDevelopment CyclicReroot
open WP.V5.Brownian.BC.Geometry

private def GraftNeighbour (g : GraftedData) (v w : GraftVertex g) : Prop :=
  ∃ j k, graftPaired g v j w k

private theorem graft_patch_connected (g : GraftedData) (h : PatchCutRules g.patch g.angles)
    (i j : InteriorIndex g.patch) :
    Relation.EqvGen (GraftNeighbour g) (.inl i) (.inl j) := by
  have hPatch := interior_pair_connected g.patch g.angles h i j
  induction hPatch with
  | rel i j hp =>
    obtain ⟨a,b,hab⟩ := hp
    have hp' := (actual_Paired_indexed (⟨g.patch.shape,g.angles⟩ : FiniteTree) _ _ _ _).mpr hab
    exact .rel _ _ ⟨a,b,Or.inl ⟨i,j,rfl,rfl,hp'⟩⟩
  | refl i => exact .refl _
  | symm i j _ ih => exact .symm _ _ ih
  | trans i j k _ _ hij hjk => exact .trans _ _ _ hij hjk

private def atChildAddress (g : GraftedData) (p : BlackPort g.patch) (w : List Bool)
    (hw : ValidAddress (g.children p) w) : GraftVertex g :=
  .inr ⟨p,⟨addressVertex (g.children p) w hw, by intro h; cases h⟩⟩

private theorem graft_child_address_connected (g : GraftedData) (p : BlackPort g.patch)
    (w : List Bool) (hw : ValidAddress (g.children p) w) :
    Relation.EqvGen (GraftNeighbour g) (.inr ⟨p,firstChildVertex g p⟩)
      (atChildAddress g p w hw) := by
  induction w using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton w b ih =>
    have hv := validAddress_of_snoc hw
    apply Relation.EqvGen.trans _ _ _ (ih hv)
    have ha : AdjacentSides (g.children p)
        (addressVertex (g.children p) w hv) (childSide b)
        (addressVertex (g.children p) (w++[b]) hw) 0 :=
      ⟨rfl,w++[b],rfl,Or.inr ⟨w,b,rfl,rfl,rfl⟩⟩
    exact .rel _ _ ⟨childSide b,0,Or.inr (Or.inl ⟨p,_,_,rfl,rfl,Or.inl ha⟩)⟩

private theorem graft_connected_from_mark (g : GraftedData) (h : PatchCutRules g.patch g.angles)
    (v : GraftVertex g) : Relation.EqvGen (GraftNeighbour g) (.inl g.mark.1) v := by
  rcases v with i | ⟨p,⟨⟨w,hw⟩,hReal⟩⟩
  · exact graft_patch_connected g h _ _
  cases w with
  | none => exact (hReal rfl).elim
  | some w =>
    let hp := mark_associatedCount_pos g.patch g.mark
    let i := portInterior g.patch hp p
    have hAttach : GraftNeighbour g (.inl i) (.inr ⟨p,firstChildVertex g p⟩) :=
      ⟨portSide g.patch p,0,Or.inr (Or.inr (Or.inl ⟨p,i,rfl,rfl,rfl,portInterior_paired g hp p⟩))⟩
    exact .trans _ _ _ (graft_patch_connected g h _ _)
      (.trans _ _ _ (.rel _ _ hAttach) (graft_child_address_connected g p w hw))

private theorem graft_chain_finite_trans (g : GraftedData) {x y z : GraftRawPoint g}
    (hxy : graftedChainEDistance g x y ≠ ∞) (hyz : graftedChainEDistance g y z ≠ ∞) :
    graftedChainEDistance g x z ≠ ∞ := by
  exact ne_of_lt ((graftedChainEDistance_triangle g x y z).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hxy,hyz⟩)))

private theorem graft_neighbour_finite (g : GraftedData)
    {v w : GraftVertex g} (hvw : GraftNeighbour g v w) (a b : Triangle) :
    graftedChainEDistance g (v,a) (w,b) ≠ ∞ := by
  classical
  obtain ⟨j,k,hp⟩ := hvw
  let x : Triangle := triangleSide j 0
  let y : Triangle := triangleSide k (graftCentre g v j + graftCentre g w k - 0)
  have hGlue := (symmetric_graft_glue_iff g (v,x) (w,y)).mpr
    (Or.inl ⟨v,w,j,k,0,hp,rfl,rfl⟩)
  have hxy : graftedChainEDistance g (v,x) (w,y) ≠ ∞ := by
    have hle := chainEDistance_le_link g (v,x) (w,y)
    rw [graftedLinkCost, ite_eq_left hGlue] at hle
    exact ne_of_lt (hle.trans_lt (by simp))
  exact graft_chain_finite_trans g (graftedChainEDistance_finite_within g v a x)
    (graft_chain_finite_trans g hxy (graftedChainEDistance_finite_within g w y b))

private theorem graft_connected_finite (g : GraftedData) {v w : GraftVertex g}
    (hv : Relation.EqvGen (GraftNeighbour g) v w) (a b : Triangle) :
    graftedChainEDistance g (v,a) (w,b) ≠ ∞ := by
  induction hv generalizing a b with
  | rel v w hv => exact graft_neighbour_finite g hv a b
  | refl v => exact graftedChainEDistance_finite_within g v a b
  | symm v w _ ih =>
    rw [graftedChainEDistance_comm]
    exact ih b a
  | trans v w u _ _ hvw hwu =>
    let c := triangleSide 0 0
    exact graft_chain_finite_trans g (hvw a c) (hwu c b)

/-- The original chain formula gives a finite pseudometric on the literal
graft. Only the real root patch's connectivity is used. -/
theorem graftMetricRegularity_of_patch (g : GraftedData) (h : PatchCutRules g.patch g.angles) :
    GraftMetricRegularity g := by
  have hf : ∀ x y, graftedChainEDistance g x y ≠ ∞ := by
    rintro ⟨v,a⟩ ⟨w,b⟩
    have hv := graft_connected_from_mark g h v
    have hw := graft_connected_from_mark g h w
    exact graft_connected_finite g (.trans _ _ _ (.symm _ _ hv) hw) a b
  refine ⟨hf,?_,?_,?_⟩
  · intro x
    simp only [graftedChainDistance, graftedChainEDistance_self, ENNReal.toReal_zero]
  · intro x y
    rw [graftedChainDistance,graftedChainDistance,graftedChainEDistance_comm]
  · intro x y z
    unfold graftedChainDistance
    rw [←ENNReal.toReal_add (hf x y) (hf y z)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf x y,hf y z⟩)
      (graftedChainEDistance_triangle g x y z)

/-- Metric regularity for the exact infinite graft at the original blob input. -/
theorem graftInfiniteStarMetric (d : InfiniteStarSeed) (h : BlobPatchCell d.1 d.2.1.1) :
    GraftMetricRegularity (infiniteGraftedData d) :=
  graftMetricRegularity_of_patch (infiniteGraftedData d) h.2.2

/-- Every original triangle map is continuous for the fixed chain metric. -/
theorem graftPiece_continuous (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) :
    Continuous (graftPiece g G v) :=
  (piece_lipschitz g G v).continuous

end WP.V5.Brownian.BC.GraftDeterministic
