import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.CircleMassPoincare
import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ComplexRadialEndpointMass

/-! The actual zero Fourier mode has its genuine differentiated integral.
Its radial mass is bounded by the actual outer mean and the radial energy of
the SAME original two-variable C1 function, without a derivative-exchange field. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

theorem continuous_circle_interval_integral (v : ℝ × ℝ → ℝ) (hv : Continuous v) :
    Continuous (fun r => ∫ theta in (0 : ℝ)..1, v (r, theta)) := by
  have h := continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) 1)
    (f := fun r theta => v (r, theta)) hv isCompact_Icc
  simpa only [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one] using h

theorem actual_zero_mode_half_mass_bound (ell R : ℝ) (hell : 0 ≤ ell) (hR : 0 ≤ R)
    (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v) :
    (∫ r in 0..R, ell * Real.cosh r * ‖actualRadialCoefficient v 0 r‖ ^ 2) ≤
      2 * ell * Real.sinh R * ‖actualRadialCoefficient v 0 R‖ ^ 2 +
        8 * ∫ r in 0..R, ell * Real.cosh r *
          (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2) := by
  let du : ℝ → ℂ := fun r =>
    actualCircleCoefficient (fun theta => fderiv ℝ v (r, theta) (1, 0)) 0
  have hdcont : Continuous du := continuous_actualCoefficientIntegral
    (fun p => fderiv ℝ v p (1, 0))
    ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const) 0
  have hmass := complex_halfCollar_mass_le_endpoint_energy ell R hell hR
    (actualRadialCoefficient v 0) du (continuous_actualCoefficientIntegral v hv.continuous 0)
    hdcont (hasDerivAt_actualRadialCoefficient v hv 0)
  have hpoint (r : ℝ) : ‖du r‖ ^ 2 ≤
      ∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2 := by
    have h := actualRadialCoefficients_radial_energy {0} v hv r
    simpa only [Finset.sum_singleton, (hasDerivAt_actualRadialCoefficient v hv 0 r).deriv]
      using h
  have hw : Continuous (fun r => ell * Real.cosh r) := continuous_const.mul Real.continuous_cosh
  have hd : Continuous (fun p : ℝ × ℝ => ‖fderiv ℝ v p (1, 0)‖ ^ 2) :=
    (((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)
  have hgrad := continuous_circle_interval_integral _ hd
  have hleft : IntervalIntegrable (fun r => ell * Real.cosh r * ‖du r‖ ^ 2) volume 0 R :=
    (hw.mul (hdcont.norm.pow 2)).intervalIntegrable 0 R
  have hright : IntervalIntegrable (fun r => ell * Real.cosh r *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2)) volume 0 R :=
    (hw.mul hgrad).intervalIntegrable 0 R
  have hmono := intervalIntegral.integral_mono_on hR hleft hright (fun r _ =>
    mul_le_mul_of_nonneg_left (hpoint r) (mul_nonneg hell (Real.cosh_pos r).le))
  linarith

end WP.V5.Stage1.FermiCollar
