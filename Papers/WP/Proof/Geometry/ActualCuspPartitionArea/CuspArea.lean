import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.QuotientArea
import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.CuspWeight

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CuspPartitionArea
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- Concrete unit-width cusp unfolding on the SAME actual SL orbit surface.
The orbit-partition premise of the generic helper is proved internally. -/
theorem actual_unit_width_cusp_area_unfold
    (P A : SL(2,ℝ)) (eps : ℝ) (heps : eps=1 ∨ eps= -1)
    (hform : inFrame P A = unipotent eps ∨ inFrame P A = -unipotent eps)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]
    (g : OrbitSurface (Subgroup.zpowers A) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℍ, cuspWeight P z * g (OrbitSurface.projection (Subgroup.zpowers A) z)) =
      ∫⁻ q : OrbitSurface (Subgroup.zpowers A), g q ∂(OrbitSurface.area (Subgroup.zpowers A)) :=
  actual_orbit_partition_lintegral (Subgroup.zpowers A) (cuspWeight P)
    (cuspWeight_measurable P) (actual_unit_width_cusp_partition P A eps heps hform) g hg

/-- The region version of actual quotient unfolding, allowing zero or infinite
area. The upstairs periodic lift is never incorrectly declared finite-area. -/
theorem actual_orbit_partition_region_area
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (w : ℍ → ℝ≥0∞) (hw : Measurable w)
    (hpart : ∀ z : ℍ, ∑' gamma : Gamma, w (gamma • z) = 1)
    (S : Set (OrbitSurface Gamma)) (hS : MeasurableSet S) :
    (∫⁻ z in OrbitSurface.projection Gamma ⁻¹' S, w z) = OrbitSurface.area Gamma S := by
  have h := actual_orbit_partition_lintegral Gamma w hw hpart
    (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
  have he : (fun z : ℍ => w z * S.indicator (fun _ => 1) (OrbitSurface.projection Gamma z)) =
      (OrbitSurface.projection Gamma ⁻¹' S).indicator w := by
    funext z
    by_cases hz : OrbitSurface.projection Gamma z ∈ S <;> simp [hz, Set.indicator]
  rw [he, lintegral_indicator ((OrbitSurface.measurable_projection Gamma) hS),
    lintegral_indicator hS] at h
  simpa only [lintegral_one, Measure.restrict_apply_univ] using h

theorem actual_unit_width_cusp_region_area
    (P A : SL(2,ℝ)) (eps : ℝ) (heps : eps=1 ∨ eps= -1)
    (hform : inFrame P A = unipotent eps ∨ inFrame P A = -unipotent eps)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]
    (S : Set (OrbitSurface (Subgroup.zpowers A))) (hS : MeasurableSet S) :
    (∫⁻ z in OrbitSurface.projection (Subgroup.zpowers A) ⁻¹' S, cuspWeight P z) =
      OrbitSurface.area (Subgroup.zpowers A) S :=
  actual_orbit_partition_region_area (Subgroup.zpowers A) (cuspWeight P)
    (cuspWeight_measurable P) (actual_unit_width_cusp_partition P A eps heps hform) S hS

end WP.V5.Stage1.CuspPartitionArea
