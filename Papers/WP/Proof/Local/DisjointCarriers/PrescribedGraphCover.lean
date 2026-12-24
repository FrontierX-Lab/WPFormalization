import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuffAtlas
import Papers.WP.Proof.Local.DisjointCarriers.SeamCover
import Papers.WP.Proof.Local.DisjointCarriers.SeamGerm
import Papers.WP.Proof.Local.DisjointCarriers.CompactCuffArc

/-! The original paired cores cover the common plane after all their actual
vertex groups and directed stable letters are included. The only ordinary
boundary input concerns each individual marked complete bordered quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open GraphSeam

/-- The ordinary finite-type end description for a single marked bordered
surface. The geometric marking carries the reference puncture ends to the
ends of the complete marked image. A parabolic end has zero label, and a
funnel has the actual positive labelled core waist. In the universal cover
this gives precisely the translates of the listed positive peripheral axes.
See Borthwick–Judge–Perry, Comment. Math. Helv. 80 (2005), pp. 485–487 and 504. -/
def ClassicalMarkedCuffBoundaryAtlas : Prop :=
  ∀ (R : CofiniteSurfaceGroup) {n : ℕ} (P : PeripheralSystem R.val n)
    (L : Fin n → ℝ) (ρ : BorderedWP.MarkedRepresentation P L),
    let Γ := BorderedWP.markedImage ρ
    let C := coreDomain Γ.val.group
    LocallyGeodesicBoundary C ∧
      ∀ z ∈ frontier C, ∃ i : {i : Fin n // 0 < L i}, ∃ a : Deck Γ,
        ∃ w ∈ axisSet (ρ.val.hom (P.generator i.val)), (a : PSL2) • w = z

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

local notation "H" => GraphSeam.generated (F.nativeAlgebra q)
local notation "V[" e "]" => D.edgeVertex e
local notation "C[" a "]" => coreDomain (ρ a).val.hom.range
local notation "a[" e "]" => prescribedCuffDeck W₀ D st x ρ e.1 e.2
local notation "A[" e "]" => axisSet a[e]

variable (ρ) in
/-- The geometry needed by the prescribed graph is indexed by its original
children and their actual positive labelled cuffs. -/
def ChildCuffAtlas : Prop :=
  ∀ c : Fin D.components, LocallyGeodesicBoundary C[c] ∧
    ∀ z ∈ frontier C[c],
      ∃ i : {i : Fin (D.boundaryCount c) // 0 < D.boundaryLengths x.val c i},
        ∃ a : (ρ c).val.hom.range,
          ∃ y ∈ axisSet ((ρ c).val.hom ((pieceReference W₀ D st c).generator i.val)),
            (a : PSL2) • y = z

theorem original_childCuffAtlas : ChildCuffAtlas ρ :=
  original_prescribed_child_cuff_atlas ρ

def tile (p : H × Fin D.components) : Set ℍ :=
  (Homeomorph.smul ((p.1 : PSL2)*q p.2)) '' C[p.2]

def allTiles : Set ℍ := ⋃ p : H × Fin D.components, F.tile q p

private theorem forward_mem (e : Fin r) : F.forward q e ∈ H := by
  apply Subgroup.subset_closure
  exact Or.inr ⟨(e,1),by rfl⟩

private theorem allTiles_invariant (g : H) (z : ℍ) (hz : z ∈ F.allTiles q) :
    (g : PSL2) • z ∈ F.allTiles q := by
  obtain ⟨⟨h,c⟩,y,hy,rfl⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨(g*h,c),y,hy,?_⟩
  change ((g : PSL2)*(h : PSL2)*q c) • y = (g : PSL2) • (((h : PSL2)*q c) • y)
  simp only [mul_smul]

private theorem allTiles_interior_invariant (g : H) (z : ℍ) (hz : z ∈ interior (F.allTiles q)) :
    (g : PSL2) • z ∈ interior (F.allTiles q) := by
  let M : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
  have hMap : M '' F.allTiles q ⊆ F.allTiles q := by
    rintro _ ⟨y,hy,rfl⟩
    exact F.allTiles_invariant q g y hy
  have h := (M.image_interior (F.allTiles q)).subset (mem_image_of_mem M hz)
  exact interior_mono hMap h

private theorem axis_in_sewn_open_union (hAtlas : ChildCuffAtlas ρ)
    (e : Fin r × Fin 2) : (Homeomorph.smul (q (V[e]))) '' A[e] ⊆ interior (F.allTiles q) := by
  obtain ⟨e,j⟩ := e
  let c := V[(e,0)]
  let d := V[(e,1)]
  have hc : LocallyGeodesicBoundary C[c] := (hAtlas c).1
  have hd : LocallyGeodesicBoundary C[d] := (hAtlas d).1
  have hPos (j : Fin 2) : 0 < D.boundaryLengths x.val (V[(e,j)]) (prescribedCuffSlot D e j) :=
    (prescribedCuffSlot_length D x e j).symm ▸ x.property e
  have hAxis0 := (ρ c).property.boundary_frontier (prescribedCuffSlot D e 0) (hPos 0)
  have hAxis1 := (ρ d).property.boundary_frontier (prescribedCuffSlot D e 1) (hPos 1)
  have hSeam := actual_matched_cuff_interior_union (coreDomain_closed _) (coreDomain_closed _)
    (coreDomain_convex _) (coreDomain_convex _) hc hd
    (ρ c).property.core_interior_nonempty (ρ d).property.core_interior_nonempty
    (F.frame e 0) (F.frame e 1) (F.motion e) (τ e)
    (F.axis_exact e 0 ▸ hAxis0) (F.axis_exact e 1 ▸ hAxis1) (F.twist e)
    (F.inward e 0) (F.inward e 1) (F.positive_crossing e)
  let M : ℍ ≃ₜ ℍ := Homeomorph.smul (q d)
  have hSubset : M '' ((Homeomorph.smul (F.motion e)) '' C[c] ∪ C[d]) ⊆ F.allTiles q := by
    rintro _ ⟨y,hy,rfl⟩
    rcases hy with ⟨z,hz,rfl⟩ | hy
    · refine mem_iUnion.mpr ⟨(⟨F.forward q e,F.forward_mem q e⟩,c),z,hz,?_⟩
      change (F.forward q e * q c) • z = q d • (F.motion e • z)
      simp only [forward,c,d,mul_smul,inv_smul_smul]
    · refine mem_iUnion.mpr ⟨(1,d),y,hy,?_⟩
      change ((1:PSL2) * q d) • y = q d • y
      rw [one_mul]
  have hTarget : M '' A[(e,1)] ⊆ interior (F.allTiles q) := by
    rw [F.axis_exact e 1]
    apply (image_mono hSeam).trans
    rw [M.image_interior]
    exact interior_mono hSubset
  fin_cases j
  · rintro _ ⟨z,hz,rfl⟩
    change z ∈ axisSet (prescribedCuffDeck W₀ D st x ρ e 0) at hz
    rw [F.axis_exact e 0] at hz
    obtain ⟨t,rfl⟩ := hz
    have hMove : F.forward q e • (q c • conjugateAxis (F.frame e 0) t) =
        q d • conjugateAxis (F.frame e 1) (τ e-t) := by
      simp only [forward,c,d,mul_smul,inv_smul_smul,F.twist]
    have hIn := hTarget ⟨_,(F.axis_exact e 1).symm ▸ mem_range_self (τ e-t),rfl⟩
    change q d • conjugateAxis (F.frame e 1) (τ e-t) ∈ interior (F.allTiles q) at hIn
    rw [← hMove] at hIn
    have hh := F.allTiles_interior_invariant q (⟨(F.forward q e)⁻¹,Subgroup.inv_mem _ (F.forward_mem q e)⟩ : H)
      _ hIn
    change q c • conjugateAxis (F.frame e 0) t ∈ interior (F.allTiles q)
    simpa only [inv_smul_smul] using hh
  · exact hTarget

theorem original_frontier_point_of_child_atlas (hAtlas : ChildCuffAtlas ρ)
    (c : Fin D.components) (z : ℍ) (hz : z ∈ frontier C[c]) :
    ∃ e : Fin r × Fin 2, ∃ _he : V[e] = c,
      ∃ a : (ρ (V[e])).val.hom.range, ∃ y ∈ A[e], (a : PSL2) • y = z := by
  obtain ⟨i,g,y,hy,hgy⟩ := (hAtlas c).2 z hz
  obtain ⟨e,he⟩ := (prescribed_positive_cuff_equiv D x).surjective ⟨c,i⟩
  have hv : V[e] = c := congrArg Sigma.fst he
  subst c
  have hi : (prescribedCuffSlot D e.1 e.2 : Fin (D.boundaryCount (V[e]))) = i.val := by
    have hSlot := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact congrArg Subtype.val hSlot
  refine ⟨e,rfl,g,y,?_,hgy⟩
  change y ∈ axisSet ((ρ (V[e])).val.hom ((pieceReference W₀ D st (V[e])).generator
    (prescribedCuffSlot D e.1 e.2)))
  rwa [hi]

theorem original_frontier_point (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (c : Fin D.components) (z : ℍ) (hz : z ∈ frontier C[c]) :
    ∃ e : Fin r × Fin 2, ∃ _he : V[e] = c,
      ∃ a : (ρ (V[e])).val.hom.range, ∃ y ∈ A[e], (a : PSL2) • y = z :=
  original_frontier_point_of_child_atlas (fun i => hAtlas _ _ _ (ρ i)) c z hz

/-- The literal translates of the closed original piece cores cover the
complete plane for the same family of prescribed twists. -/
theorem actual_prescribed_graph_core_cover_of_child_atlas (hAtlas : ChildCuffAtlas ρ)
    (root : Fin D.components) :
    ∀ z : ℍ, ∃ (c : Fin D.components) (g : H) (x₀ : ℍ),
      x₀ ∈ C[c] ∧ (g : PSL2) • (q c • x₀) = z := by
  classical
  have hArc (e : Fin r × Fin 2) := exists_compact_axial_representatives a[e]
    ((ρ (V[e])).property.boundary_axial (prescribedCuffSlot D e.1 e.2)
      ((prescribedCuffSlot_length D x e.1 e.2).symm ▸ x.property _))
  choose K hK hAxisK hKOrbit using hArc
  let L : Set ℍ := ⋃ e : Fin r × Fin 2, (Homeomorph.smul (q (V[e]))) '' K e
  have hL : IsCompact L := isCompact_iUnion fun e => (hK e).image (Homeomorph.smul (q (V[e]))).continuous
  have hLI : L ⊆ interior (F.allTiles q) := by
    rw [iUnion_subset_iff]
    exact fun e => (image_mono (hAxisK e)).trans (F.axis_in_sewn_open_union q hAtlas e)
  obtain ⟨z,hz⟩ := (ρ root).property.core_interior_nonempty
  have hNE : (F.allTiles q).Nonempty :=
    ⟨q root • z,mem_iUnion.mpr ⟨(1,root),z,interior_subset hz,by simp⟩⟩
  have hRep : ∀ p : H × Fin D.components, ∀ y ∈ frontier (F.tile q p),
      ∃ g : H, ∃ w ∈ L, (g : PSL2) • w = y := by
    rintro ⟨g,c⟩ y hy
    change y ∈ frontier ((Homeomorph.smul ((g : PSL2)*q c)) '' C[c]) at hy
    rw [← (Homeomorph.smul ((g : PSL2)*q c)).image_frontier] at hy
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨e,he,b,y,hy,hby⟩ := original_frontier_point_of_child_atlas hAtlas c v hv
    subst c
    obtain ⟨k,s,hs,hks⟩ := hKOrbit e y hy
    have hCuff : a[e] ∈ (ρ (V[e])).val.hom.range := ⟨_,rfl⟩
    have hu : (b : PSL2)*(a[e]) ^ k ∈ (ρ (V[e])).val.hom.range :=
      Subgroup.mul_mem _ b.property (Subgroup.zpow_mem _ hCuff k)
    have hMove : q (V[e]) * ((b : PSL2)*(a[e]) ^ k) * (q (V[e]))⁻¹ ∈ H :=
      Subgroup.subset_closure (Or.inl ⟨V[e],⟨_,hu,rfl⟩⟩)
    refine ⟨g*⟨_,hMove⟩,q (V[e]) • s,mem_iUnion.mpr ⟨e,s,hs,rfl⟩,?_⟩
    change ((g : PSL2) * (q (V[e]) * ((b : PSL2)*(a[e]) ^ k) * (q (V[e]))⁻¹)) • (q (V[e]) • s) =
      ((g : PSL2) * q (V[e])) • v
    simp only [mul_smul,inv_smul_smul,hks,hby]
  have hCover := hyperbolic_cover_of_compact_seams (F.tile q) L hL (F.allTiles q) rfl hNE hLI
    (fun g : H => isometry_smul ℍ (g : PSL2)) (F.allTiles_invariant q) hRep
  intro z
  have hz : z ∈ F.allTiles q := by rw [hCover]; trivial
  obtain ⟨⟨g,c⟩,z₀,hz₀,hEq⟩ := mem_iUnion.mp hz
  change ((g : PSL2) * q c) • z₀ = z at hEq
  exact ⟨c,g,z₀,hz₀,by simpa only [mul_smul] using hEq⟩

theorem actual_prescribed_graph_core_cover (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (root : Fin D.components) :
    ∀ z : ℍ, ∃ (c : Fin D.components) (g : H) (x₀ : ℍ),
      x₀ ∈ C[c] ∧ (g : PSL2) • (q c • x₀) = z :=
  F.actual_prescribed_graph_core_cover_of_child_atlas q (fun i => hAtlas _ _ _ (ρ i)) root

/-- The same cover on the prescribed original source follows from the
already registered Fricke geometry of its own children. -/
theorem actual_prescribed_graph_core_cover_of_original_children (root : Fin D.components) :
    ∀ z : ℍ, ∃ (c : Fin D.components) (g : H) (x₀ : ℍ),
      x₀ ∈ C[c] ∧ (g : PSL2) • (q c • x₀) = z :=
  F.actual_prescribed_graph_core_cover_of_child_atlas q original_childCuffAtlas root

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
