import Papers.WP.Proof.Volumes.FirstCorrection.ZeroKernelJets
import Papers.WP.Proof.Analysis.Taylor

/-! Low inverse-kernel coefficients at the genuine zero parameter. -/
noncomputable section
namespace WP.Analysis

lemma barK_zero_origin_jet (n : ℕ) :
    iteratedDeriv n (barK 0) 0 =
      ((Real.pi : ℂ)^2/2)^n*(-1 : ℂ)^n/(oddFactorial n : ℂ) := by
  rw [barK_zero_parameter_iterated, mul_zero, iteratedDeriv_K_zero,
    iteratedDeriv_X_succ_zero]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma barK_zero_origin_coeff_one : WP.coeff (barK 0) 1 = -(Real.pi : ℂ)^2/6 := by
  rw [WP.coeff, barK_zero_origin_jet]
  norm_num [oddFactorial, Finset.prod_range_succ]
  ring

lemma barK_zero_origin_coeff_two : WP.coeff (barK 0) 2 = (Real.pi : ℂ)^4/120 := by
  rw [WP.coeff, barK_zero_origin_jet]
  norm_num [oddFactorial, Finset.prod_range_succ]
  ring

lemma coeff_one_inverse_unit {𝕜 : Type*} [Field 𝕜]
    (f : PowerSeries 𝕜) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 1 f⁻¹ = -PowerSeries.coeff 1 f := by
  rw [PowerSeries.coeff_inv]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} := rfl
  rw [h]
  simp [hf, PowerSeries.coeff_zero_eq_constantCoeff]

lemma coeff_two_inverse_unit {𝕜 : Type*} [Field 𝕜]
    (f : PowerSeries 𝕜) (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.coeff 2 f⁻¹ = (PowerSeries.coeff 1 f)^2-PowerSeries.coeff 2 f := by
  rw [PowerSeries.coeff_inv]
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2), (1,1), (2,0)} := rfl
  rw [h]
  simp [hf, PowerSeries.coeff_zero_eq_constantCoeff, coeff_one_inverse_unit f hf]
  ring

lemma theta_one_zero_parameter : theta 0 1 = Real.pi^2/6 := by
  have hzero : barK 0 0 = 1 := barK_zero 0 ⟨le_rfl, y₀_pos⟩
  have hi := congrArg (PowerSeries.coeff 1)
    (taylor_inv ((barK_differentiable 0).analyticAt 0) (hzero.trans_ne one_ne_zero))
  rw [taylor_coeff, coeff_one_inverse_unit _ (by simp [hzero]), taylor_coeff,
    barK_zero_origin_coeff_one] at hi
  rw [theta, realCoeff, hi]
  norm_num [← Complex.ofReal_pow]
  ring

lemma theta_two_zero_parameter : theta 0 2 = 7*Real.pi^4/360 := by
  have hzero : barK 0 0 = 1 := barK_zero 0 ⟨le_rfl, y₀_pos⟩
  have hi := congrArg (PowerSeries.coeff 2)
    (taylor_inv ((barK_differentiable 0).analyticAt 0) (hzero.trans_ne one_ne_zero))
  rw [taylor_coeff, coeff_two_inverse_unit _ (by simp [hzero]), taylor_coeff,
    taylor_coeff, barK_zero_origin_coeff_one, barK_zero_origin_coeff_two] at hi
  have he : (-(Real.pi : ℂ)^2/6)^2-(Real.pi : ℂ)^4/120 =
      ((7*Real.pi^4/360 : ℝ) : ℂ) := by push_cast; ring
  rw [theta, realCoeff, hi, he, Complex.ofReal_re]

end WP.Analysis
