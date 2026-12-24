import Papers.WP.Proof.Analysis.BesselODE
import Papers.WP.Proof.Analysis.BesselSturmEnergy

/-! Every complex zero of the actual order-zero Bessel series is real. -/
noncomputable section
namespace WP.Analysis

/-- The J₀ solution normalized at zero obeys a real Sturm energy identity on
any complex radial segment; consequently its squared root parameter is real
and nonnegative. -/
theorem derivX_root_real_nonneg (w : ℂ) (hw : deriv X w = 0) :
    w.im = 0 ∧ 0 ≤ w.re := by
  let u : ℝ → ℂ := fun t => deriv X ((t : ℂ) * w)
  let v : ℝ → ℂ := fun t => w * iteratedDeriv 2 X ((t : ℂ) * w)
  have hf : Differentiable ℂ (deriv X) := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_X_differentiable 1
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    have h := (hf ((t : ℂ) * w)).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).mul_const w)
    convert h.comp_ofReal using 1 <;>
      simp only [u, v, Function.comp_def, id_eq, iteratedDeriv_succ,
        iteratedDeriv_zero, mul_one, mul_comm]
  have hv : ContinuousOn v (Set.Icc 0 1) := by
    exact (continuous_const.mul ((iteratedDeriv_X_differentiable 2).continuous.comp
      (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  have hode (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * v t) (-w * u t) t := by
    have h := (hasDerivAt_id (t : ℂ)).mul
      (((iteratedDeriv_X_differentiable 2 ((t : ℂ) * w)).hasDerivAt.comp (t : ℂ)
        ((hasDerivAt_id (t : ℂ)).mul_const w)).const_mul w)
    have he : (1 : ℂ) * (w * iteratedDeriv 2 X ((t : ℂ) * w)) +
        (t : ℂ) * (w * (deriv (iteratedDeriv 2 X) ((t : ℂ) * w) * (1 * w))) =
        -w * u t := by
      have hrec := X_complex_ode_iterated 1 ((t : ℂ) * w)
      simp only [Nat.cast_one, one_mul, iteratedDeriv_one] at hrec
      change _ + _ = -w * deriv X ((t : ℂ) * w)
      rw [← iteratedDeriv_succ]
      linear_combination w * hrec
    convert h.comp_ofReal using 1
    · rfl
    · simpa only [Function.comp_def, id_eq] using he.symm
  apply bessel_sturm_parameter_real_nonneg u v w
    (fun t _ => hu t) hv (fun t _ => hode t)
  · dsimp [u]
    simpa only [Nat.zero_add, iteratedDeriv_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_mul] using iteratedDeriv_X_succ_zero 0
  · simpa [u] using hw

/-- Every zero of the original complex J₀ power series lies on the real axis. -/
theorem besselJ0_zeros_real_proved (z : ℂ) (hz : besselJ₀ z = 0) : z.im = 0 := by
  have hroot : deriv X (z ^ 2 / 4) = 0 := by
    rw [← besselJ0_eq_X_deriv_square]
    exact hz
  let w : ℂ := z ^ 2 / 4
  obtain ⟨hi, hr⟩ := derivX_root_real_nonneg w hroot
  have he : z ^ 2 = 4 * w := by dsimp [w]; ring
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, hi] at hre him
  have hprod : z.re * z.im = 0 := by nlinarith [him]
  rcases mul_eq_zero.mp hprod with h | h
  · rw [h] at hre
    nlinarith [sq_nonneg z.im]
  · exact h

end WP.Analysis
