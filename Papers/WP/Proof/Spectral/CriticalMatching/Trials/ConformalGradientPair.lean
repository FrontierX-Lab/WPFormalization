import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Mathlib.Analysis.Complex.Norm

/-! The sesquilinear gradient pairing in the original complex chart and
its transformation under a genuine hyperbolic deck motion. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Task2.CriticalMoving.ActualOperator

def gradientPair (U V : ℂ →L[ℝ] ℂ) : ℂ :=
  conj (U 1) * V 1 + conj (U Complex.I) * V Complex.I

theorem gradientPair_conj (U V : ℂ →L[ℝ] ℂ) :
    conj (gradientPair U V) = gradientPair V U := by
  simp [gradientPair,mul_comm]

theorem gradientPair_self_nonneg (U : ℂ →L[ℝ] ℂ) : 0 ≤ (gradientPair U U).re := by
  simp only [gradientPair,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul]
  nlinarith [sq_nonneg (U 1).re,sq_nonneg (U 1).im,
    sq_nonneg (U Complex.I).re,sq_nonneg (U Complex.I).im]

private theorem paired_gradient_conformal (U V : ℂ →L[ℝ] ℂ) (a : ℂ) :
    conj (U (1*a)) * V (1*a) + conj (U (Complex.I*a)) * V (Complex.I*a) =
      ((‖a‖^2 : ℝ) : ℂ) * gradientPair U V := by
  have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have hai : Complex.I*a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hN : ‖a‖^2 = a.re*a.re + a.im*a.im := by
    rw [Complex.sq_norm]
    rfl
  have hEval (T : ℂ →L[ℝ] ℂ) (x y : ℝ) :
      T (x • (1 : ℂ) + y • Complex.I) = (x : ℂ) * T 1 + (y : ℂ) * T Complex.I := by
    rw [map_add, map_smul, map_smul]
    rfl
  have hA (T : ℂ →L[ℝ] ℂ) : T a = (a.re : ℂ) * T 1 + (a.im : ℂ) * T Complex.I :=
    (congrArg T ha).trans (hEval T a.re a.im)
  rw [one_mul, hA U, hA V, hai, hEval U, hEval V, hN]
  simp only [gradientPair,map_add,map_mul,map_neg,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

def hyperbolicGradientPair (f g : ℂ → ℂ) (z : ℍ) : ℂ :=
  ((z.im^2 : ℝ) : ℂ) * gradientPair (fderiv ℝ f (z : ℂ)) (fderiv ℝ g (z : ℂ))

theorem hyperbolicGradientPair_smul (A : SL(2,ℝ)) (z : ℍ)
    {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f ((A • z : ℍ) : ℂ))
    (hg : DifferentiableAt ℝ g ((A • z : ℍ) : ℂ)) :
    let M := WP.V5.Spectral.FilledWeightCocycle.mobiusComplex A
    hyperbolicGradientPair (f ∘ M) (g ∘ M) z = hyperbolicGradientPair f g (A • z) := by
  open WP.V5.Spectral.FilledWeightCocycle in
  intro M
  have hMz : M (z : ℂ) = ((A • z : ℍ) : ℂ) := by
    simp only [M,mobiusComplex,UpperHalfPlane.ofComplex_apply]
  have hMA := UpperHalfPlane.analyticAt_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp) z
  change AnalyticAt ℂ M (z : ℂ) at hMA
  have hM := hMA.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hF : DifferentiableAt ℝ f (M (z : ℂ)) := hMz ▸ hf
  have hG : DifferentiableAt ℝ g (M (z : ℂ)) := hMz ▸ hg
  have hScale : z.im^2 * ‖deriv M (z : ℂ)‖^2 = (A • z).im^2 := by
    have hh := mobius_hyperbolic_weight A z
    change 1/z.im^2 = (1/(A • z).im^2)*‖deriv M (z : ℂ)‖^2 at hh
    have hz := z.im_ne_zero
    have hz' := (A • z).im_ne_zero
    field_simp [hz,hz'] at hh
    simpa [mul_comm,mul_assoc,mul_left_comm] using hh.symm
  unfold hyperbolicGradientPair
  rw [(hF.hasFDerivAt.comp (z : ℂ) hM).fderiv,
    (hG.hasFDerivAt.comp (z : ℂ) hM).fderiv]
  change ((z.im^2 : ℝ) : ℂ) *
    (conj (fderiv ℝ f (M (z : ℂ)) (1 * deriv M (z : ℂ))) *
      fderiv ℝ g (M (z : ℂ)) (1 * deriv M (z : ℂ))
      + conj (fderiv ℝ f (M (z : ℂ)) (Complex.I * deriv M (z : ℂ))) *
        fderiv ℝ g (M (z : ℂ)) (Complex.I * deriv M (z : ℂ))) = _
  rw [paired_gradient_conformal, ← mul_assoc, ← Complex.ofReal_mul,hScale,hMz]

end WP.V5.Task2.CriticalMoving.ActualOperator
