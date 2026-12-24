import Papers.WP.Proof.Analysis.GammaStirling

/-!
# Fixed real shifts of the Stirling main term

An elementary logarithmic estimate controls the effect of a fixed shift, with
an explicit threshold ensuring positivity of both arguments. This module uses
no unproved Gamma ratio asymptotic.
-/

noncomputable section
namespace WP.Analysis
open Real

/-- A fixed real shift changes the logarithmic Stirling main term by
`a * log x`, with an explicit error of order `1 / x`. -/
theorem logGammaMain_shift_error (x a : ℝ) (hx : 2 ≤ x)
    (ha : 2 * |a| + 2 ≤ x) :
    |logGammaMain (x + a) - logGammaMain x - a * log x| ≤
      (2 * (|a| + 1) ^ 2) / x := by
  have hx0 : 0 < x := by linarith
  have ha_low : -|a| ≤ a := neg_abs_le a
  have ha_up : a ≤ |a| := le_abs_self a
  have hxa : 0 < x + a := by linarith [abs_nonneg a]
  have hcoef : 0 ≤ x + a - 1 / 2 := by linarith [abs_nonneg a]
  have hden : x ≤ 2 * (x + a) := by linarith [abs_nonneg a]
  have hratio : 0 < (x + a) / x := div_pos hxa hx0
  have hu := Real.log_le_sub_one_of_pos hratio
  have hl := Real.one_sub_inv_le_log_of_pos hratio
  rw [Real.log_div hxa.ne' hx0.ne'] at hu hl
  have hu' := mul_le_mul_of_nonneg_left hu hcoef
  have hl' := mul_le_mul_of_nonneg_left hl hcoef
  have hident : logGammaMain (x + a) - logGammaMain x - a * log x =
      (x + a - 1 / 2) * (log (x + a) - log x) - a := by
    unfold logGammaMain
    ring
  have hu_alg : (x + a - 1 / 2) * ((x + a) / x - 1) - a =
      a * (a - 1 / 2) / x := by
    field_simp
    ring
  have hl_alg : (x + a - 1 / 2) * (1 - ((x + a) / x)⁻¹) - a =
      -a / (2 * (x + a)) := by
    rw [inv_div]
    field_simp
    ring
  have hupper : a * (a - 1 / 2) / x ≤ (2 * (|a| + 1) ^ 2) / x := by
    apply div_le_div_of_nonneg_right _ hx0.le
    nlinarith [sq_abs a, abs_nonneg a]
  have hlower_aux : a / (2 * (x + a)) ≤ (2 * (|a| + 1) ^ 2) / x := by
    calc
      a / (2 * (x + a)) ≤ |a| / (2 * (x + a)) :=
        div_le_div_of_nonneg_right ha_up (by positivity)
      _ ≤ |a| / x := div_le_div_of_nonneg_left (abs_nonneg a) hx0 hden
      _ ≤ (2 * (|a| + 1) ^ 2) / x := by
        apply div_le_div_of_nonneg_right _ hx0.le
        nlinarith [sq_nonneg (|a| + 1), sq_nonneg (|a|), abs_nonneg a]
  rw [hident, abs_le]
  constructor
  · rw [neg_div] at hl_alg
    linarith
  · linarith

end WP.Analysis
