import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Density
import Papers.WP.Proof.Geometry.ActualCuspCalibration.CompactEstimate
import Papers.WP.Proof.Geometry.ActualCuspCalibration.BoundaryEstimate

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff
namespace WP.V5.Stage1.CuspCoordinate
open WP.V5.Stage1.CuspCalibration WP.V5.Stage1.PeriodicPartition

/-- The literal coordinate GG curl integral is exactly the actual
intrinsic Poincare-volume divergence integral. No metric normalization
or integration equality is supplied as an interface field. -/
theorem periodic_divergence_coordinate_integral (S : Set ℍ) (hS : MeasurableSet S)
    (R : ℝ) (hR : 0 < R) :
    (∫ z in S, periodicCuspTest R (z : ℂ) -
      z.im * fderiv ℝ (periodicCuspTest R) (z : ℂ) Complex.I) =
      ∫ w in UpperHalfPlane.coe '' S, periodicCuspTest R w/w.im^2 -
        fderiv ℝ (periodicCuspTest R) w Complex.I/w.im := by
  have hc : Continuous (fun w : ℂ => periodicCuspTest R w -
      w.im * fderiv ℝ (periodicCuspTest R) w Complex.I) :=
    (periodicCuspTest_contDiff R hR).continuous.sub
      (Complex.continuous_im.mul
        (((periodicCuspTest_contDiff R hR).continuous_fderiv (by simp)).clm_apply continuous_const))
  have he := coordinate_area_integral S hS _ hc.measurable
  change (∫ z in S, periodicCuspTest R (z : ℂ) -
    z.im * fderiv ℝ (periodicCuspTest R) (z : ℂ) Complex.I) = _ at he
  rw [he]
  apply setIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS)
  rintro w ⟨z,_hz,rfl⟩
  have hy : (z : ℂ).im ≠ 0 := z.im_ne_zero
  field_simp

/-- A genuine compact-test inequality on the SAME normalized periodic
lift. The right side is weighted frontier H1; it may be infinite.
This combines actual GG with exact coordinate/metric normalization. -/
theorem normalized_periodic_divergence_le_weighted_boundary
    (S : Set ℍ) (hS : MeasurableSet S)
    (hfront : ∀ T : Set ℂ, IsCompact T → T ⊆ {w : ℂ | 0 < w.im} →
      (Measure.hausdorffMeasure 1 : Measure ℂ)
        (frontier (UpperHalfPlane.coe '' S) ∩ T) ≠ ⊤)
    (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal |∫ z in S, periodicCuspTest R (z : ℂ) -
      z.im * fderiv ℝ (periodicCuspTest R) (z : ℂ) Complex.I| ≤
      ∫⁻ z in frontier S, ENNReal.ofReal (periodWeight 1 z.re)
        ∂(Measure.hausdorffMeasure 1 : Measure ℍ) := by
  obtain ⟨_hdiv,hi,hgg⟩ := periodic_cusp_compact_calibration_local
    (UpperHalfPlane.coe '' S)
    (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS) hfront R hR
  rw [periodic_divergence_coordinate_integral S hS R hR]
  exact (ENNReal.ofReal_le_ofReal hgg).trans
    (periodicCuspTest_boundary_integral_le S R hR hi)

end WP.V5.Stage1.CuspCoordinate
