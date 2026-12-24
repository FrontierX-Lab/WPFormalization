import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual oriented Poincaré density obeys the coordinate flux
identity under any smooth parametrization of the upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private theorem real_fderiv_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} {p : E} (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hY : y p ≠ 0) (u : E) :
    fderiv ℝ (fun q => x q / y q) p u =
      (fderiv ℝ x p u * y p - x p * fderiv ℝ y p u) / y p ^ 2 := by
  have hInv := (hasDerivAt_inv hY).comp_hasFDerivAt p hy.hasFDerivAt
  have h := hx.hasFDerivAt.mul hInv
  rw [show (fun q => x q / y q) = x * ((fun s : ℝ => s⁻¹) ∘ y) from
    funext (fun q => div_eq_mul_inv _ _),h.fderiv]
  simp only [Function.comp_apply,add_apply,smul_apply,smul_eq_mul]
  field_simp
  ring

/-- The pullback coefficient of the actual Poincaré area in an ordered
pair of parameter directions. -/
def poincarePullbackDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E → ℝ) (a b : E) (p : E) : ℝ :=
  (fderiv ℝ x p a * fderiv ℝ y p b - fderiv ℝ x p b * fderiv ℝ y p a) / y p ^ 2

private theorem derivative_poincarePullbackDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E → ℝ} {p : E} (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hPos : y p ≠ 0)
    (a b c : E) :
    fderiv ℝ (poincarePullbackDensity x y a b) p c =
      (((fderiv ℝ (fderiv ℝ x) p c a * fderiv ℝ y p b +
          fderiv ℝ x p a * fderiv ℝ (fderiv ℝ y) p c b) -
        (fderiv ℝ (fderiv ℝ x) p c b * fderiv ℝ y p a +
          fderiv ℝ x p b * fderiv ℝ (fderiv ℝ y) p c a)) * y p ^ 2 -
        (fderiv ℝ x p a * fderiv ℝ y p b - fderiv ℝ x p b * fderiv ℝ y p a) *
          (2 * y p * fderiv ℝ y p c)) / (y p ^ 2)^2 := by
  have hDiff (f : E → ℝ) (hf : ContDiffAt ℝ 2 f p) (v : E) : HasFDerivAt (fun z => fderiv ℝ f z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
      (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  let N (z : E) := fderiv ℝ x z a * fderiv ℝ y z b - fderiv ℝ x z b * fderiv ℝ y z a
  have hN := ((hDiff x hx a).mul (hDiff y hy b)).sub ((hDiff x hx b).mul (hDiff y hy a))
  change HasFDerivAt N _ p at hN
  have hY := (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hYY := hY.mul hY
  have hSq : (fun z => y z ^ 2) = y * y := funext fun z => pow_two _
  rw [← hSq] at hYY
  change fderiv ℝ (fun z => N z / y z ^ 2) p c = _
  rw [real_fderiv_div_apply hN.differentiableAt hYY.differentiableAt (pow_ne_zero 2 hPos),hN.fderiv,hYY.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    add_apply,sub_apply,smul_apply,smul_eq_mul]
  dsimp only [N]
  ring

/-- The cyclic directional derivatives of the actual pulled-back area
coefficient cancel. This is the pointwise area-to-flux identity for a
smooth ambient motion in the original planar coordinates. -/
theorem poincare_pullback_density_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E → ℝ) (p a b c : E) (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hPos : y p ≠ 0) :
    fderiv ℝ (poincarePullbackDensity x y a b) p c =
      fderiv ℝ (poincarePullbackDensity x y c b) p a -
        fderiv ℝ (poincarePullbackDensity x y c a) p b := by
  have hX := hx.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)
  have hY := hy.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)
  rw [derivative_poincarePullbackDensity hx hy hPos a b c,
    derivative_poincarePullbackDensity hx hy hPos c b a,
    derivative_poincarePullbackDensity hx hy hPos c a b]
  rw [hX.eq a c,hX.eq b c,hX.eq b a,hY.eq a c,hY.eq b c,hY.eq b a]
  ring

end WP.Spectral.RelativeGeodesic
