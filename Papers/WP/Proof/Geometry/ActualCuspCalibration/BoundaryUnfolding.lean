import Papers.WP.Proof.Geometry.QuotientHausdorff.Unfolding
import Papers.WP.Proof.Geometry.ActualCuspPartitionArea.CuspArea

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CuspCalibration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspPartitionArea WP.V5.Stage1.QuotientH1

/-- The genuine orbit partition unfolds NORMALIZED H1, independently of
volume. The partition is an ordinary helper hypothesis, discharged below
for the already constructed actual unit-width cusp weight. -/
theorem orbit_partition_hausdorff_lintegral
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (w : ℍ → ℝ≥0∞) (hw : Measurable w)
    (hpart : ∀ z : ℍ, ∑' gamma : Gamma, w (gamma • z) = 1)
    (g : OrbitSurface Gamma → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℍ, w z * g (OrbitSurface.projection Gamma z)
      ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) =
      ∫⁻ q : OrbitSurface Gamma, g q
        ∂(Measure.hausdorffMeasure 1 : Measure (OrbitSurface Gamma)) := by
  let D := OrbitSurface.fundamentalDomain Gamma
  have hm (gamma : Gamma) : Measurable
      (fun z : ℍ => w (gamma • z) * g (OrbitSurface.projection Gamma z)) :=
    (hw.comp (measurable_const_smul gamma)).mul
      (hg.comp (OrbitSurface.measurable_projection Gamma))
  calc
    _ = ∑' gamma : Gamma, ∫⁻ z in D,
        w (gamma • z) * g (OrbitSurface.projection Gamma z)
          ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
      rw [hausdorff_one_lintegral_eq_tsum_fundamentalDomain Gamma]
      apply tsum_congr
      intro gamma
      simp only [OrbitSurface.projection_smul, D]
    _ = ∫⁻ z in D, ∑' gamma : Gamma,
        w (gamma • z) * g (OrbitSurface.projection Gamma z)
          ∂(Measure.hausdorffMeasure 1 : Measure ℍ) :=
      (lintegral_tsum (fun gamma => (hm gamma).aemeasurable)).symm
    _ = ∫⁻ z in D, g (OrbitSurface.projection Gamma z)
          ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
      apply lintegral_congr
      intro z
      rw [ENNReal.tsum_mul_right, hpart z, one_mul]
    _ = _ := (quotient_lintegral_eq_fundamentalDomain Gamma g hg).symm

/-- On an actual quotient set, including its WHOLE frontier, the concrete
partition integrates to its H1. Zero and infinite boundary mass are allowed. -/
theorem orbit_partition_region_hausdorff
    (Gamma : Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (w : ℍ → ℝ≥0∞) (hw : Measurable w)
    (hpart : ∀ z : ℍ, ∑' gamma : Gamma, w (gamma • z) = 1)
    (S : Set (OrbitSurface Gamma)) (hS : MeasurableSet S) :
    (∫⁻ z in OrbitSurface.projection Gamma ⁻¹' S, w z
      ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) =
        (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Gamma)) S := by
  have h := orbit_partition_hausdorff_lintegral Gamma w hw hpart
    (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
  have he : (fun z : ℍ => w z * S.indicator (fun _ => 1) (OrbitSurface.projection Gamma z)) =
      (OrbitSurface.projection Gamma ⁻¹' S).indicator w := by
    funext z
    by_cases hz : OrbitSurface.projection Gamma z ∈ S <;> simp [hz, Set.indicator]
  rw [he, lintegral_indicator ((OrbitSurface.measurable_projection Gamma) hS),
    lintegral_indicator hS] at h
  simpa only [lintegral_one, Measure.restrict_apply_univ] using h

open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The actual signed unit-width cusp, retaining both SL trace signs and
both oriented generator signs, has exactly the quotient H1 normalization. -/
theorem actual_unit_width_cusp_boundary_unfold
    (P A : SL(2,ℝ)) (eps : ℝ) (heps : eps=1 ∨ eps= -1)
    (hform : inFrame P A = unipotent eps ∨ inFrame P A = -unipotent eps)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]
    (S : Set (OrbitSurface (Subgroup.zpowers A))) (hS : MeasurableSet S) :
    (∫⁻ z in OrbitSurface.projection (Subgroup.zpowers A) ⁻¹' S, cuspWeight P z
      ∂(Measure.hausdorffMeasure 1 : Measure ℍ)) =
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface (Subgroup.zpowers A))) S :=
  orbit_partition_region_hausdorff (Subgroup.zpowers A) (cuspWeight P)
    (cuspWeight_measurable P) (actual_unit_width_cusp_partition P A eps heps hform) S hS

end WP.V5.Stage1.CuspCalibration
