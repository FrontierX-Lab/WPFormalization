import Papers.WP.Proof.Geometry.ActualCompactCalibration.CuspCutoff

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace WP.V5.Stage1.CompactCalibration

/-- Exact vertical derivative of the literal compact cutoff. The horizontal
cutoff creates no divergence error for the vertical cusp calibration. -/
theorem cuspCutoff_vertical_derivative (R M : ℝ) (z : ℂ) (hy : 0 < z.im) :
    fderiv ℝ (cuspCutoff R M) z Complex.I =
      radialCutoff (z.re/M) * deriv radialCutoff (Real.log z.im/R) / (R*z.im) := by
  have hdx := ((Complex.reCLM.hasFDerivAt (x := z)).mul_const M⁻¹)
  have hdy := ((Real.hasDerivAt_log hy.ne').comp_hasFDerivAt z
    Complex.imCLM.hasFDerivAt).mul_const R⁻¹
  have hx := ((radialCutoff_contDiff.differentiable (by simp) (z.re/M)).hasDerivAt).comp_hasFDerivAt z hdx
  have hh := ((radialCutoff_contDiff.differentiable (by simp)
    (Real.log z.im/R)).hasDerivAt).comp_hasFDerivAt z hdy
  have h := hx.mul hh
  change HasFDerivAt (fun w : ℂ => radialCutoff (w.re/M) *
    radialCutoff (Real.log w.im/R)) _ z at h
  have he : cuspCutoff R M =ᶠ[𝓝 z]
      (fun w : ℂ => radialCutoff (w.re/M) * radialCutoff (Real.log w.im/R)) := by
    filter_upwards [(Complex.continuous_im.tendsto z).eventually (Ioi_mem_nhds hy)] with w hw
    exact ite_eq_left hw
  rw [he.fderiv_eq, h.fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, smul_eq_mul]
  simp only [Function.comp_apply]
  ring

/-- The actual logarithmic cutoff error has the uniform density bound C/R.
C is chosen once for the fixed cutoff, before all scales and points. -/
theorem actual_cusp_cutoff_error_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R M : ℝ, 0 < R → ∀ z : ℂ, 0 < z.im →
      |fderiv ℝ (cuspCutoff R M) z Complex.I / z.im| ≤ C/R * (1/z.im^2) := by
  obtain ⟨C, hC, hder⟩ := radialCutoff_derivative_bounded
  refine ⟨C, hC, fun R M hR z hy => ?_⟩
  rw [cuspCutoff_vertical_derivative R M z hy]
  have hb := radialCutoff_bounds (z.re/M)
  have hd := hder (Real.log z.im/R)
  have hmul : |radialCutoff (z.re/M) * deriv radialCutoff (Real.log z.im/R)| ≤ C := by
    rw [abs_mul, abs_of_nonneg hb.1]
    calc
      _ ≤ 1 * |deriv radialCutoff (Real.log z.im/R)| :=
        mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
      _ ≤ C := by simpa using hd
  rw [div_div, abs_div, abs_of_pos (mul_pos (mul_pos hR hy) hy)]
  calc
    _ ≤ C / (R*z.im*z.im) := div_le_div_of_nonneg_right hmul (by positivity)
    _ = _ := by field_simp

/-- Every fixed point of the actual upper half plane is eventually on the
plateau as BOTH concrete scales increase. No compactness inference is used. -/
theorem cuspCutoff_diagonal_eventually_one (z : ℂ) (hy : 0 < z.im) :
    ∀ᶠ n : ℕ in atTop, cuspCutoff (n+1 : ℝ) (n+1 : ℝ) z = 1 := by
  filter_upwards [radialCutoff_scaled_eventually_one z.re,
    radialCutoff_scaled_eventually_one (Real.log z.im)] with n hx hh
  simp only [cuspCutoff, ite_eq_left hy, hx, hh, mul_one]

end WP.V5.Stage1.CompactCalibration
