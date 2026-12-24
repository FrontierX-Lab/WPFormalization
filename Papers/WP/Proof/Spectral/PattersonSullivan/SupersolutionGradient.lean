import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyDensity
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The compact-test quadratic inequality for a positive supersolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate UpperHalfPlane

namespace WP.V5.Task2.CriticalMoving.ActualOperator

private theorem positive_weight_directional_le (x y a b d t : ℝ) (ht : 0 < t) :
    d * (((2*x*a + 2*y*b)*t - (x^2+y^2)*d) / t^2) ≤ a^2+b^2 := by
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos ht)]
  nlinarith only [sq_nonneg (t*a-d*x), sq_nonneg (t*b-d*y)]

/-- The Picone test for a complex function and a positive real weight. -/
def positiveSupersolutionTest (U : ℂ → ℂ) (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((((U z).re ^ 2 + (U z).im ^ 2) / φ z) : ℝ)

private theorem positiveSupersolutionTest_directional_le (U : ℂ → ℂ) (φ : ℂ → ℝ) (z e : ℂ)
    (hU : DifferentiableAt ℝ U z) (hφ : DifferentiableAt ℝ φ z) (hPos : 0 < φ z) :
    (conj (fderiv ℝ (positiveSupersolutionTest U φ) z e) *
      fderiv ℝ (fun w => (φ w : ℂ)) z e).re ≤ ‖fderiv ℝ U z e‖ ^ 2 := by
  let R (w : ℂ) := (U w).re
  let I (w : ℂ) := (U w).im
  let Q (w : ℂ) := R w ^ 2 + I w ^ 2
  have hr := Complex.reCLM.hasFDerivAt.comp z hU.hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp z hU.hasFDerivAt
  have hr' : DifferentiableAt ℝ R z := hr.differentiableAt
  have hi' : DifferentiableAt ℝ I z := hi.differentiableAt
  have hrE : fderiv ℝ R z e = (fderiv ℝ U z e).re := by
    rw [show fderiv ℝ R z = _ from hr.fderiv]
    rfl
  have hiE : fderiv ℝ I z e = (fderiv ℝ U z e).im := by
    rw [show fderiv ℝ I z = _ from hi.fderiv]
    rfl
  have hQ : DifferentiableAt ℝ Q z := (hr'.pow 2).add (hi'.pow 2)
  have hQE : fderiv ℝ Q z e =
      2 * (U z).re * (fderiv ℝ U z e).re + 2 * (U z).im * (fderiv ℝ U z e).im := by
    have h := (hr'.hasFDerivAt.pow 2).add (hi'.hasFDerivAt.pow 2)
    rw [show fderiv ℝ Q z = _ from h.fderiv]
    simp only [add_apply, smul_apply,
      smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul, hrE, hiE, R, I]
    ring
  have hInv := (hasFDerivAt_inv hPos.ne').comp z hφ.hasFDerivAt
  have hDiv := hQ.hasFDerivAt.mul hInv
  have hTest := Complex.ofRealCLM.hasFDerivAt.comp z hDiv
  have hPhi := Complex.ofRealCLM.hasFDerivAt.comp z hφ.hasFDerivAt
  have hPhiE : fderiv ℝ (fun w => (φ w : ℂ)) z e = (fderiv ℝ φ z e : ℂ) := by
    rw [show fderiv ℝ (fun w => (φ w : ℂ)) z = _ from hPhi.fderiv]
    rfl
  have hTestE : fderiv ℝ (positiveSupersolutionTest U φ) z e =
      ((fderiv ℝ (fun w => Q w * (φ w)⁻¹) z e : ℝ) : ℂ) := by
    change (fderiv ℝ (fun w => ((Q w / φ w : ℝ) : ℂ)) z) e = _
    simp_rw [div_eq_mul_inv]
    change (fderiv ℝ (Complex.ofRealCLM ∘ (Q * ((fun x : ℝ => x⁻¹) ∘ φ))) z) e =
      ((fderiv ℝ (Q * ((fun x : ℝ => x⁻¹) ∘ φ)) z e : ℝ) : ℂ)
    rw [hTest.fderiv, hDiv.fderiv]
    rfl
  have hQuot : fderiv ℝ (fun w => Q w * (φ w)⁻¹) z e =
      ((2*(U z).re*(fderiv ℝ U z e).re + 2*(U z).im*(fderiv ℝ U z e).im) * φ z -
        ((U z).re^2+(U z).im^2) * fderiv ℝ φ z e) / (φ z)^2 := by
    change (fderiv ℝ (Q * ((fun x : ℝ => x⁻¹) ∘ φ)) z) e = _
    rw [hDiv.fderiv]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Function.comp_apply, hQE, Q, R, I]
    field_simp [hPos.ne'] <;> ring
  rw [hPhiE, hTestE, hQuot, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply, mul_comm _ (fderiv ℝ φ z e)]
  simpa only [pow_two] using positive_weight_directional_le (U z).re (U z).im
    (fderiv ℝ U z e).re (fderiv ℝ U z e).im (fderiv ℝ φ z e) (φ z) hPos

/-- On the actual upper half-plane the Picone test pairs with the weight's
hyperbolic gradient at most as much as the test function's own energy. -/
theorem positiveSupersolution_gradient_le (U : ℂ → ℂ) (φ : ℂ → ℝ) (z : ℍ)
    (hU : DifferentiableAt ℝ U (z : ℂ)) (hφ : DifferentiableAt ℝ φ (z : ℂ))
    (hPos : 0 < φ z) :
    (hyperbolicGradientPair (positiveSupersolutionTest U φ) (fun w => (φ w : ℂ)) z).re ≤
      (hyperbolicGradientPair U U z).re := by
  have h₁ := positiveSupersolutionTest_directional_le U φ (z : ℂ) 1 hU hφ hPos
  have h₂ := positiveSupersolutionTest_directional_le U φ (z : ℂ) Complex.I hU hφ hPos
  rw [hyperbolicGradientPair_self_re]
  change (((z.im ^ 2 : ℝ) : ℂ) * _).re ≤ _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (by
      simp only [gradientPair, Complex.add_re]
      exact add_le_add h₁ h₂) (sq_nonneg z.im)

end WP.V5.Task2.CriticalMoving.ActualOperator
