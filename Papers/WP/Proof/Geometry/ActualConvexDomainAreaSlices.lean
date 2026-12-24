import Papers.WP.Proof.Geometry.ActualEvenMetricDouble

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ)

/-- The actual Borel transversal slice, using the proved global Γ selector, not a closed cell. -/
def quotientAreaSlice (t : Set (Space Γ C)) : Set ℍ :=
  OrbitSurface.projection Γ ⁻¹' (Subtype.val '' t) ∩ OrbitSurface.fundamentalDomain Γ

lemma quotientAreaSlice_measurable (hi : Invariant Γ C) (hc : IsClosed C)
    (t : Set (Space Γ C)) (ht : MeasurableSet t) : MeasurableSet (quotientAreaSlice Γ C t) := by
  have himage := (MeasurableEmbedding.subtype_coe
    (imageDomain_closed Γ C hi hc).measurableSet).measurableSet_image' ht
  exact (himage.preimage (OrbitSurface.measurable_projection Γ)).inter
    (OrbitSurface.measurable_fundamentalDomain Γ)

lemma quotientAreaSlice_subset (hi : Invariant Γ C) (t : Set (Space Γ C)) :
    quotientAreaSlice Γ C t ⊆ C := by
  intro x hx
  rw [← preimage_imageDomain Γ C hi]
  obtain ⟨p, _hp, he⟩ := hx.1
  change OrbitSurface.projection Γ x ∈ imageDomain Γ C
  rw [← he]
  exact p.property

/-- Every original Q point has an actual representative in this particular injective slice. -/
theorem exists_quotientAreaSlice_representative (hi : Invariant Γ C)
    (t : Set (Space Γ C)) (p : Space Γ C) (hp : p ∈ t) :
    ∃ (x : ℍ) (hx : x ∈ C), x ∈ quotientAreaSlice Γ C t ∧
      restrictedProjection Γ C ⟨x, hx⟩ = p := by
  have hpD : p.val ∈ OrbitSurface.projection Γ '' OrbitSurface.fundamentalDomain Γ := by
    rw [OrbitSurface.image_fundamentalDomain Γ]
    trivial
  obtain ⟨x, hxD, hxp⟩ := hpD
  have hx : x ∈ quotientAreaSlice Γ C t := ⟨⟨p, hp, hxp.symm⟩, hxD⟩
  exact ⟨x, quotientAreaSlice_subset Γ C hi t hx, hx, Subtype.ext hxp⟩

lemma quotientAreaSlice_project_mem (t : Set (Space Γ C)) (x : C)
    (hx : x.val ∈ quotientAreaSlice Γ C t) : restrictedProjection Γ C x ∈ t := by
  obtain ⟨p, hp, he⟩ := hx.1
  have heq : p = restrictedProjection Γ C x := Subtype.ext he
  exact heq ▸ hp

/-- Exact physical normalization from the original canonical Γ area. -/
theorem quotientAreaSlice_volume (hi : Invariant Γ C) (hc : IsClosed C)
    (t : Set (Space Γ C)) (ht : MeasurableSet t) :
    volume (quotientAreaSlice Γ C t) = canonicalArea Γ C t := by
  have himage : MeasurableSet (Subtype.val '' t) :=
    (MeasurableEmbedding.subtype_coe
      (imageDomain_closed Γ C hi hc).measurableSet).measurableSet_image' ht
  rw [canonicalArea_apply Γ C hi hc, OrbitSurface.area_apply Γ himage]
  rfl

end WP.Geometry.HyperbolicModel.ConvexDomain
