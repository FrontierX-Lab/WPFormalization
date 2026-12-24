import Papers.WP.Proof.Geometry.ActualCompactCalibration.PlaneField
import Papers.WP.Proof.Geometry.Classical.CompactTestGaussGreen

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.CompactCalibration

/-- A genuine compact-test application to the actual dx/y calibration.
No global model area bound, arbitrary normal trace or desired error is a
premise. The compact support and location of chi are ordinary test-function
hypotheses; quotient averaging and exhaustion are separate OWN obligations. -/
theorem compact_plane_calibration_estimate
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤)
    (chi : ℂ → ℝ) (hc : ContDiff ℝ 1 chi) (hcompact : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {z : ℂ | 0 < z.im}) :
    IntegrableOn (fun z : ℂ => chi z / z.im^2 - fderiv ℝ chi z Complex.I / z.im) E ∧
      IntegrableOn (fun z : ℂ => |chi z| / |z.im|) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, chi z / z.im^2 - fderiv ℝ chi z Complex.I / z.im| ≤
        ∫ z in frontier E, |chi z| / |z.im|
          ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
  have h := WP.Geometry.Classical.compact_test_divergence_boundary_bound E hE hfront
    (planeTestField chi) (planeTestField_contDiff hc hs)
    (planeTestField_hasCompactSupport hcompact)
  simpa only [planeTestField_divergence hc hs, planeTestField_norm] using h

end WP.V5.Stage1.CompactCalibration
