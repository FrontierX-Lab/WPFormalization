import Papers.WP.Proof.Geometry.ActualCuspCalibration.PeriodicTest
import Papers.WP.Proof.Geometry.ActualPositiveBuffer.CuspBuffer

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ContDiff
namespace WP.V5.Stage1.CuspCalibration
open WP.V5.Stage1.CompactCalibration WP.V5.Stage1.PositiveBuffer

/-- The exact compact-test GG application to the concrete periodic test.
Local frontier finiteness is required only INSIDE the actual upper half
plane. Artificial buffer boundaries contribute zero because the field
has support strictly inside the buffer. -/
theorem periodic_cusp_compact_calibration_local
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤)
    (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => periodicCuspTest R z / z.im^2 -
      fderiv ℝ (periodicCuspTest R) z Complex.I / z.im) E ∧
      IntegrableOn (fun z : ℂ => |periodicCuspTest R z| / |z.im|) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, periodicCuspTest R z / z.im^2 -
        fderiv ℝ (periodicCuspTest R) z Complex.I / z.im| ≤
        ∫ z in frontier E, |periodicCuspTest R z| / |z.im|
          ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
  obtain ⟨hU,hcomp,hpos,hbuf⟩ := cuspBuffer_geometry R 1 hR zero_lt_one
  have hc : ContDiff ℝ 1 (periodicCuspTest R) :=
    (periodicCuspTest_contDiff R hR).of_le (by simp)
  have hspos := periodicCuspTest_tsupport_positive R hR
  have hsf : tsupport (planeTestField (periodicCuspTest R)) ⊆ cuspBuffer R 1 :=
    (closure_mono (planeTestField_support_subset (periodicCuspTest R))).trans
      ((periodicCuspTest_tsupport_subset R).trans
        (cuspCutoff_tsupport_in_buffer R 1 hR zero_lt_one))
  have h := compact_test_localized {z : ℂ | 0 < z.im} E (cuspBuffer R 1)
    hE hU hcomp hpos hfront hbuf
    (planeTestField (periodicCuspTest R)) (planeTestField_contDiff hc hspos)
    (planeTestField_hasCompactSupport (periodicCuspTest_hasCompactSupport R hR)) hsf
  simpa only [planeTestField_divergence hc hspos, planeTestField_norm] using h

end WP.V5.Stage1.CuspCalibration
