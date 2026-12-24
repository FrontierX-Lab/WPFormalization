import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyDensity

/-! Pointwise quadratic energy identity for real cutoffs on the actual
conformal model of the quotient Laplacian. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane ComplexConjugate

namespace WP.V5.Task2.CriticalMoving.ActualOperator

/-- The exact cutoff product rule for the original hyperbolic gradient
pairing, using a real scalar cutoff. -/
theorem hyperbolicGradientPair_cutoff_identity {c : ℂ → ℝ} {U : ℂ → ℂ} (z : ℍ)
    (hc : DifferentiableAt ℝ c (z : ℂ)) (hU : DifferentiableAt ℝ U (z : ℂ)) :
    (hyperbolicGradientPair (fun w => (c w : ℂ) * U w)
      (fun w => (c w : ℂ) * U w) z).re =
      (hyperbolicGradientPair (fun w => (c w : ℂ) ^ 2 * U w) U z).re +
      (hyperbolicGradientPair (fun w => (c w : ℂ)) (fun w => (c w : ℂ)) z).re *
        ‖U z‖ ^ 2 := by
  let C (w : ℂ) : ℂ := c w
  let r : ℝ := c z
  let a : ℂ := U z
  let d (v : ℂ) := fderiv ℝ c (z : ℂ) v
  let b (v : ℂ) := fderiv ℝ U (z : ℂ) v
  have hC := Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ) hc.hasFDerivAt
  change HasFDerivAt C (Complex.ofRealCLM.comp (fderiv ℝ c (z : ℂ))) (z : ℂ) at hC
  have hd (v : ℂ) : fderiv ℝ C (z : ℂ) v = (d v : ℂ) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hC.fderiv
  have hFirst (v : ℂ) : fderiv ℝ (fun w => C w * U w) (z : ℂ) v =
      ((r : ℂ) * b v + (d v : ℂ) * a) := by
    rw [fderiv_fun_mul hC.differentiableAt hU]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hd, smul_eq_mul]
    change (r : ℂ) * b v + a * (d v : ℂ) = _
    ring
  have hSecond (v : ℂ) : fderiv ℝ (fun w => C w ^ 2 * U w) (z : ℂ) v =
      ((r ^ 2 : ℝ) : ℂ) * b v + ((2 * r * d v : ℝ) : ℂ) * a := by
    simp only [pow_two]
    change fderiv ℝ (fun w => (C * C) w * U w) (z : ℂ) v = _
    rw [fderiv_fun_mul (hC.differentiableAt.mul hC.differentiableAt) hU]
    change ((C z * C z) • fderiv ℝ U (z : ℂ) +
      U z • fderiv ℝ (fun w => C w * C w) (z : ℂ)) v = _
    rw [fderiv_fun_mul hC.differentiableAt hC.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hd, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    change (r : ℂ) * (r : ℂ) * b v +
      a * ((r : ℂ) * (d v : ℂ) + (r : ℂ) * (d v : ℂ)) =
      (r : ℂ) * (r : ℂ) * b v + 2 * (r : ℂ) * (d v : ℂ) * a
    ring
  change (hyperbolicGradientPair (fun w => C w * U w) (fun w => C w * U w) z).re =
    (hyperbolicGradientPair (fun w => C w ^ 2 * U w) U z).re +
      (hyperbolicGradientPair C C z).re * ‖a‖ ^ 2
  simp only [hyperbolicGradientPair, gradientPair, hFirst, hSecond, hd, b, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply, mul_zero,
    zero_mul, sub_zero, zero_add, add_zero]
  ring

end WP.V5.Task2.CriticalMoving.ActualOperator
