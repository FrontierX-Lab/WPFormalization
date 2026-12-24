import Mathlib

/-! The weighted Cauchy--Schwarz step used in Appendix M.2.

This file proves an integral inequality; it assumes neither a surface--star
comparison nor a desired energy estimate. No additional classical result is used.
-/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

/-- Completing the square keeps the original, unsquared integral of the derivative. -/
theorem weighted_integral_cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w v : X → ℝ) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hv : Integrable v μ) (he : Integrable (fun x => w x * v x ^ 2) μ)
    (hi : Integrable (fun x => (w x)⁻¹) μ)
    (hI : 0 < ∫ x, (w x)⁻¹ ∂μ) :
    (∫ x, v x ∂μ) ^ 2 ≤ (∫ x, (w x)⁻¹ ∂μ) * ∫ x, w x * v x ^ 2 ∂μ := by
  let J := ∫ x, v x ∂μ
  let I := ∫ x, (w x)⁻¹ ∂μ
  let c := J / I
  have heq : (fun x => w x * (v x - c / w x) ^ 2) =ᵐ[μ]
      (fun x => w x * v x ^ 2 - (2 * c) * v x + c ^ 2 * (w x)⁻¹) := by
    filter_upwards [hw] with x hx
    field_simp
    ring
  have hint : Integrable (fun x => w x * (v x - c / w x) ^ 2) μ :=
    ((he.sub (hv.const_mul (2 * c))).add (hi.const_mul (c ^ 2))).congr heq.symm
  have hnonneg : 0 ≤ ∫ x, w x * (v x - c / w x) ^ 2 ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  rw [integral_congr_ae heq] at hnonneg
  change 0 ≤ ∫ x, ((fun x => w x * v x ^ 2) - fun x => (2 * c) * v x) x +
    (fun x => c ^ 2 * (w x)⁻¹) x ∂μ at hnonneg
  rw [integral_add (he.sub (hv.const_mul (2 * c))) (hi.const_mul (c ^ 2))] at hnonneg
  simp only [Pi.sub_apply] at hnonneg
  rw [integral_sub he (hv.const_mul (2 * c)), integral_const_mul,
    integral_const_mul] at hnonneg
  have hI' : 0 < I := hI
  have hc : c * I = J := div_mul_cancel₀ J (ne_of_gt hI')
  have hc2 := congrArg (fun x : ℝ => x ^ 2) hc
  have hcJ := congrArg (fun x : ℝ => x * J) hc
  change 0 ≤ (∫ x, w x * v x ^ 2 ∂μ) - 2 * c * J + c ^ 2 * I at hnonneg
  change J ^ 2 ≤ I * ∫ x, w x * v x ^ 2 ∂μ
  have hscaled := mul_nonneg hI'.le hnonneg
  nlinarith

/-- The interval form retains the whole endpoint difference by the fundamental theorem. -/
theorem weighted_endpoint_bound (a b : ℝ) (hab : a ≤ b)
    (w u du : ℝ → ℝ) (hw : ∀ x ∈ Icc a b, 0 < w x)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (du x) x)
    (hv : IntervalIntegrable du volume a b)
    (he : IntervalIntegrable (fun x => w x * du x ^ 2) volume a b)
    (hi : IntervalIntegrable (fun x => (w x)⁻¹) volume a b)
    (hI : 0 < ∫ x in a..b, (w x)⁻¹) :
    (u b - u a) ^ 2 ≤
      (∫ x in a..b, (w x)⁻¹) * ∫ x in a..b, w x * du x ^ 2 := by
  have hftc : (∫ x in a..b, du x) = u b - u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hab] using hu) hv
  rw [← hftc]
  simp only [intervalIntegral.integral_of_le hab] at *
  apply weighted_integral_cauchy
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hw x ⟨hx.1.le, hx.2⟩
  · exact hv.1
  · exact he.1
  · exact hi.1
  · exact hI

end WP.V5.Stage1.FermiCollar
