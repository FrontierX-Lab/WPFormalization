import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry
import Papers.WP.Proof.Local.CutTree.Classical

/-! The original labelled cuffs are the actual lifted walls between the
chambers of the prescribed parent. The sewing map identifies their whole
axes, and the two upstairs chambers are distinct also for a loop edge. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam
open WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

private theorem forward_smul_cuff_point (e : Fin r) (t : ℝ) :
    F.forward q e • (q (D.edgeVertex (e,0)) • conjugateAxis (F.frame e 0) t) =
      q (D.edgeVertex (e,1)) • conjugateAxis (F.frame e 1) (τ e - t) := by
  simp only [forward,mul_smul,inv_smul_smul,F.twist]

/-- The specified motion matches the whole placed axes in the plane. -/
theorem forward_image_placedAxis (e : Fin r) :
    (Homeomorph.smul (F.forward q e)) '' F.placedAxis q (e,0) =
      F.placedAxis q (e,1) := by
  ext p
  constructor
  · rintro ⟨_,⟨_,⟨t,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨τ e-t,rfl⟩,(F.forward_smul_cuff_point q e t).symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨τ e-t,rfl⟩,rfl⟩,?_⟩
    change F.forward q e • (q (D.edgeVertex (e,0)) • conjugateAxis (F.frame e 0) (τ e-t)) =
      q (D.edgeVertex (e,1)) • conjugateAxis (F.frame e 1) t
    simpa only [sub_sub_cancel] using F.forward_smul_cuff_point q e (τ e-t)

private theorem forward_mem_generated (e : Fin r) :
    F.forward q e ∈ GraphSeam.generated (F.nativeAlgebra q) := by
  apply Subgroup.subset_closure
  right
  exact ⟨(e,1),rfl⟩

/-- The prescribed transition is an actual deck transformation of the
same sewn parent. -/
def forwardParentDeck (Γ : SurfaceGroup)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q)) (e : Fin r) : Deck Γ :=
  ⟨F.forward q e,hDeck.symm ▸ F.forward_mem_generated q e⟩

/-- Each placed half-axis is an original lift of its own ordered waist. -/
theorem placedAxis_eq_parent_cut_lift (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1)) (e : Fin r) (j : Fin 2) :
    ∃ g : Deck Γ,
      F.placedAxis q (e,j) = (fun z : ℍ => (g : PSL2) • z) '' range (cut e).axis := by
  fin_cases j
  · let g := F.forwardParentDeck q Γ hDeck e
    refine ⟨g⁻¹,?_⟩
    rw [hAxis e,← F.forward_image_placedAxis q e,Set.image_image]
    change _ = (fun z : ℍ => (F.forward q e)⁻¹ • (F.forward q e • z)) '' _
    simp only [inv_smul_smul,Set.image_id']
    rfl
  · refine ⟨1,?_⟩
    rw [hAxis e]
    change _ = (fun z : ℍ => (1 : PSL2) • z) '' _
    simp only [one_smul,Set.image_id']
    rfl

/-- The full placed half-axis lies in the original open chamber frontier
and also in the frontier of its closed core. -/
theorem placedAxis_subset_chamber_frontiers (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (s : Fin r × Fin 2) :
    F.placedAxis q s ⊆ frontier (componentRegion Γ cut (C (D.edgeVertex s))) ∧
    F.placedAxis q s ⊆ frontier (closure (componentRegion Γ cut (C (D.edgeVertex s)))) := by
  let i := D.edgeVertex s
  let M : ℍ ≃ₜ ℍ := Homeomorph.smul (q i)
  have hCore : closure (componentRegion Γ cut (C i)) = placedClosedCore (ρ := ρ) q i :=
    (congrArg closure (hCh i)).trans (placedInterior_closure (ρ := ρ) q i)
  have hInt : interior (placedClosedCore (ρ := ρ) q i) = placedInterior (ρ := ρ) q i :=
    (M.image_interior _).symm
  have hClosed : IsClosed (placedClosedCore (ρ := ρ) q i) :=
    M.isClosedMap _ (WP.V5.Local.CoreCover.coreDomain_closed _)
  have hOpen : IsOpen (componentRegion Γ cut (C i)) :=
    componentRegion_isOpen Γ cut (C i)
  have hFront : frontier (closure (componentRegion Γ cut (C i))) =
      frontier (componentRegion Γ cut (C i)) := by
    rw [frontier,frontier,hCore,hClosed.closure_eq,hInt,hOpen.interior_eq,hCh i]
  have hSubset : F.placedAxis q s ⊆ frontier (closure (componentRegion Γ cut (C i))) := by
    rw [hCore]
    change M '' _ ⊆ frontier (M '' WP.V5.Local.CoreCover.coreDomain (ρ i).val.hom.range)
    rw [← M.image_frontier]
    exact image_mono (F.axis_in_marked_frontier s)
  exact ⟨hFront ▸ hSubset,hSubset⟩

/-- Put the two prescribed half-axes on their common lifted line.
The named upstairs germs are distinct even when their downstairs
pieces are the same. -/
theorem forward_cut_chambers_adjacent (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (e : Fin r) :
    let g := F.forwardParentDeck q Γ hDeck e
    let c₀ := componentAction Γ cut g (C (D.edgeVertex (e,0)))
    let c₁ := C (D.edgeVertex (e,1))
    c₀ ≠ c₁ ∧
      range (cut e).axis ⊆ frontier (componentRegion Γ cut c₀) ∧
      range (cut e).axis ⊆ frontier (componentRegion Γ cut c₁) ∧
      (dualGraph Γ cut).Adj c₀ c₁ := by
  dsimp only
  let g := F.forwardParentDeck q Γ hDeck e
  let i := D.edgeVertex (e,0)
  let j := D.edgeVertex (e,1)
  let c₀ := componentAction Γ cut g (C i)
  let c₁ := C j
  have hNot : c₀ ≠ c₁ := by
    intro h
    obtain ⟨hij,hG⟩ := F.translate_prescribed_chamber_label_and_stabilizer q Γ cut
      hDeck hConnect (hCh i) (hCh j) g h
    let p := q i • conjugateAxis (F.frame e 0) 0
    have hp : p ∈ F.placedAxis q (e,0) := ⟨_,mem_range_self 0,rfl⟩
    have hgp : (g : PSL2) • p ∈ F.placedAxis q (e,1) := by
      rw [← F.forward_image_placedAxis q e]
      exact ⟨p,hp,rfl⟩
    have hlabels := (F.placedAxis_hit_by_vertex q hij
      (⟨g,hG⟩ : (F.nativeAlgebra q).group i) hp hgp).1
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hlabels)
  rw [hAxis e]
  have h₀ : F.placedAxis q (e,1) ⊆ frontier (componentRegion Γ cut c₀) := by
    let L : LiftedWall Γ cut := ⟨F.placedAxis q (e,0),by
      obtain ⟨b,hb⟩ := F.placedAxis_eq_parent_cut_lift q Γ cut hDeck hAxis e 0
      exact ⟨e,b,hb⟩⟩
    have hF := moveWall_frontier Γ cut g L (F.placedAxis_subset_chamber_frontiers q Γ cut C hCh (e,0)).1
    change (Homeomorph.smul (F.forward q e)) '' F.placedAxis q (e,0) ⊆ _ at hF
    rwa [F.forward_image_placedAxis q e] at hF
  have h₁ : F.placedAxis q (e,1) ⊆ frontier (componentRegion Γ cut c₁) :=
    (F.placedAxis_subset_chamber_frontiers q Γ cut C hCh (e,1)).1
  let L : LiftedWall Γ cut := ⟨F.placedAxis q (e,1),by
    obtain ⟨b,hb⟩ := F.placedAxis_eq_parent_cut_lift q Γ cut hDeck hAxis e 1
    exact ⟨e,b,hb⟩⟩
  exact ⟨hNot,h₀,h₁,hNot,L,h₀,h₁⟩

/-- The original piece index labels exactly the connected components of the
actual downstairs complement. This equivalence uses the prescribed chambers. -/
def prescribedDownstairsVertexEquiv_of_child_atlas (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (hs : IsSimpleCut Γ cut)
    (root : Fin D.components) (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i) :
    Fin D.components ≃ DownstairsVertex Γ cut := by
  refine Equiv.ofBijective (fun i => downstairsComponent Γ cut (C i)) ⟨?_,?_⟩
  · intro i j hij
    obtain ⟨g,hg⟩ := (Classical.downstairs_component_orbit Γ cut hs (C i) (C j)).mp hij
    exact (F.translate_prescribed_chamber_label_and_stabilizer q Γ cut
      hDeck hConnect (hCh i) (hCh j) g hg).1
  · intro v
    obtain ⟨c,rfl⟩ := downstairsComponent_surjective Γ cut v
    obtain ⟨i,g,k,hK,hg⟩ :=
      F.exists_translate_prescribed_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes hAtlas root c
    have hKC : k = C i := componentRegion_injective Γ cut (hK.trans (hCh i).symm)
    exact ⟨i,(Classical.downstairs_component_orbit Γ cut hs (C i) c).mpr ⟨g,hKC ▸ hg⟩⟩

/-- The original piece index labels exactly the connected components of the
actual downstairs complement. This equivalence uses the prescribed chambers. -/
def prescribedDownstairsVertexEquiv (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (hs : IsSimpleCut Γ cut)
    (root : Fin D.components) (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i) :
    Fin D.components ≃ DownstairsVertex Γ cut :=
  F.prescribedDownstairsVertexEquiv_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) hs root C hCh

/-- The actual downstairs component order is determined by the proved
local atlases of these prescribed children. -/
def prescribedDownstairsVertexEquiv_of_original_children (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hs : IsSimpleCut Γ cut)
    (root : Fin D.components) (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i) :
    Fin D.components ≃ DownstairsVertex Γ cut :=
  F.prescribedDownstairsVertexEquiv_of_child_atlas q Γ cut hDeck hConnect hAxes
    (original_childCuffAtlas (ρ := ρ)) hs root C hCh

theorem prescribedDownstairsVertexEquiv_apply (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (hs : IsSimpleCut Γ cut)
    (root : Fin D.components) (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (i : Fin D.components) :
    F.prescribedDownstairsVertexEquiv q Γ cut hDeck hConnect hAxes hAtlas hs root C hCh i =
      downstairsComponent Γ cut (C i) := rfl

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
