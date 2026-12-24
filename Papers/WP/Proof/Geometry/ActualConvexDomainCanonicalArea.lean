import Papers.WP.Proof.Geometry.ActualConvexDomainOrbitSubspace
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.ConvexDomain
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ)

/-- The original actual ambient area, restricted to the actual orbit image via subtype comap. -/
def canonicalArea : Measure (Space Γ C) := (OrbitSurface.area Γ).comap Subtype.val

lemma canonicalArea_apply (hC : Invariant Γ C) (hc : IsClosed C) (A : Set (Space Γ C)) :
    canonicalArea Γ C A = OrbitSurface.area Γ (Subtype.val '' A) :=
  comap_subtype_coe_apply (imageDomain_closed Γ C hC hc).measurableSet _ A

lemma canonicalArea_map (hC : Invariant Γ C) (hc : IsClosed C) :
    (canonicalArea Γ C).map Subtype.val = (OrbitSurface.area Γ).restrict (imageDomain Γ C) :=
  map_comap_subtype_coe (imageDomain_closed Γ C hC hc).measurableSet _

lemma canonicalArea_univ (hC : Invariant Γ C) (hc : IsClosed C) :
    canonicalArea Γ C univ = OrbitSurface.area Γ (imageDomain Γ C) := by
  rw [canonicalArea_apply Γ C hC hc]
  simp only [image_univ, Subtype.range_coe]

/-- This is the actual ambient frontier viewed as a subset of the actual domain quotient. -/
def boundary : Set (Space Γ C) := Subtype.val ⁻¹' frontier (imageDomain Γ C)

lemma boundary_area_zero (hC : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) : canonicalArea Γ C (boundary Γ C) = 0 := by
  have ha : OrbitSurface.area Γ (frontier (imageDomain Γ C)) = 0 := by
    rw [OrbitSurface.area_apply Γ isClosed_frontier.measurableSet, preimage_frontier Γ C hC]
    exact measure_mono_null inter_subset_left (frontier_volume_zero C hgeo)
  rw [canonicalArea_apply Γ C hC hc]
  exact measure_mono_null (image_preimage_subset Subtype.val _) ha

lemma local_area (hC : Invariant Γ C) (hc : IsClosed C) (base : C)
    (z : ℍ) (hz : z ∈ interior C) :
    ∃ r > 0, ball z r ⊆ C ∧
      WP.External.HyperbolicPacking.IsometryOn (projection Γ C base) (ball z r) ∧
      ∀ A ⊆ ball z r, MeasurableSet A →
        canonicalArea Γ C (projection Γ C base '' A) = volume A := by
  obtain ⟨r, hr, hball, hi⟩ := exists_local_projection_isometry Γ C base z hz
  refine ⟨r, hr, hball, hi, ?_⟩
  intro A hA hm
  rw [canonicalArea_apply Γ C hC hc, image_image]
  have he : (Subtype.val ∘ projection Γ C base) '' A = OrbitSurface.projection Γ '' A := by
    apply Set.EqOn.image_eq
    intro x hx
    exact projection_val_of_mem Γ C base x (hball (hA hx))
  change OrbitSurface.area Γ ((Subtype.val ∘ projection Γ C base) '' A) = volume A
  rw [he]
  apply OrbitSurface.area_image Γ hm
  intro x hx y hy heq
  have hq : projection Γ C base x = projection Γ C base y := by
    apply Subtype.ext
    rw [projection_val_of_mem Γ C base x (hball (hA hx)),
      projection_val_of_mem Γ C base y (hball (hA hy))]
    exact heq
  apply dist_eq_zero.mp
  rw [← hi x (hA hx) y (hA hy), hq, dist_self]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma imageDomain_univ : imageDomain Γ univ = univ := by
  exact image_univ_of_surjective (OrbitSurface.projection_surjective Γ)

/-- The whole-domain specialization has precisely the old metric under subtype inclusion. -/
def univIsometryEquiv : Space Γ univ ≃ᵢ OrbitSurface Γ where
  toEquiv := ((Homeomorph.setCongr (imageDomain_univ Γ)).trans (Homeomorph.Set.univ _)).toEquiv
  isometry_toFun := fun _ _ => rfl

lemma univ_area_map : (canonicalArea Γ univ).map (univIsometryEquiv Γ) = OrbitSurface.area Γ := by
  have hinv : Invariant Γ univ := fun _ _ _ => mem_univ _
  change (canonicalArea Γ univ).map Subtype.val = _
  rw [canonicalArea_map Γ univ hinv isClosed_univ, imageDomain_univ, Measure.restrict_univ]

omit [IsCancelSMul Γ ℍ] in
lemma univ_projection (base : (univ : Set ℍ)) (z : ℍ) :
    univIsometryEquiv Γ (projection Γ univ base z) = OrbitSurface.projection Γ z :=
  projection_val_of_mem Γ univ base z (mem_univ z)

end WP.Geometry.HyperbolicModel.ConvexDomain
