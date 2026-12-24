import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The area coordinate has ordinary Lebesgue density on both model ends,
in the positive waist Fermi metric and its zero-waist cusp limit. -/

noncomputable section
set_option autoImplicit false

open Function Set MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- The true radial Fermi density ell cosh(r) changes to Lebesgue density
under the signed area coordinate ell sinh(r). -/
theorem positive_pinching_radial_area_change (ell a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r in a..b, ell * Real.cosh r * f (ell * Real.sinh r)) =
      ∫ x in (ell * Real.sinh a)..(ell * Real.sinh b), f x := by
  let g (r : ℝ) := ell * Real.sinh r
  let g' (r : ℝ) := ell * Real.cosh r
  have hD (r : ℝ) : HasDerivAt g (g' r) r := (Real.hasDerivAt_sinh r).const_mul ell
  have hC : Continuous g' := Real.continuous_cosh.const_mul ell
  simpa only [g,g',Function.comp_apply,mul_comm (f _)] using
    intervalIntegral.integral_comp_mul_deriv (a := a) (b := b) (fun r _ => hD r) hC.continuousOn hf

/-- The true cusp area density y⁻² likewise changes to Lebesgue density
under the positive area coordinate a=1/y. -/
theorem zero_pinching_radial_area_change (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ y in b⁻¹..a⁻¹, (y ^ 2)⁻¹ * f y⁻¹) = ∫ x in a..b, f x := by
  have hb : 0 < b := ha.trans_le hab
  have hOrd : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
  have hPos (y : ℝ) (hy : y ∈ uIcc b⁻¹ a⁻¹) : 0 < y := by
    rw [uIcc_of_le hOrd] at hy
    exact (inv_pos.mpr hb).trans_le hy.1
  have hCont : ContinuousOn (fun y : ℝ => -(y ^ 2)⁻¹) (uIcc b⁻¹ a⁻¹) :=
    (((continuous_id.pow 2).continuousOn.inv₀
      (fun y hy => pow_ne_zero 2 (hPos y hy).ne'))).neg
  have hSub := intervalIntegral.integral_comp_mul_deriv (a := b⁻¹) (b := a⁻¹)
    (fun y hy => hasDerivAt_inv (hPos y hy).ne') hCont hf
  simp only [Function.comp_apply,inv_inv] at hSub
  calc
    _ = -(∫ y in b⁻¹..a⁻¹, f y⁻¹ * -(y ^ 2)⁻¹) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro y _
      ring
    _ = -(∫ x in b..a, f x) := by rw [hSub]
    _ = _ := by rw [intervalIntegral.integral_symm a b,neg_neg]

end WP.V5.Spectral.SchulzeExact
