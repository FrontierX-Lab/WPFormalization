import Papers.WP.Proof.Analysis.GammaShift

/-! Fixed-shift Gamma ratio estimates from the real Stirling bound. -/
noncomputable section
namespace WP.Analysis
open Real

/-- A uniform constant for the logarithmic fixed-shift Gamma ratio. -/
def gammaRatioLogBound (a b : ℝ) : ℝ :=
  32 + 2 * (|a| + 1) ^ 2 + 2 * (|b| + 1) ^ 2

/-- Fixed real shifts preserve the `O(1/x)` logarithmic error. -/
theorem logGamma_ratio_error (x a b : ℝ)
    (ha : 2 * |a| + 4 ≤ x) (hb : 2 * |b| + 4 ≤ x) :
    |log (Gamma (x + a)) - log (Gamma (x + b)) - (a - b) * log x|
      ≤ gammaRatioLogBound a b / x := by
  have hx4 : 4 ≤ x := by linarith [abs_nonneg a]
  have hx0 : 0 < x := by linarith
  have hxa : 2 ≤ x + a := by linarith [neg_abs_le a]
  have hxb : 2 ≤ x + b := by linarith [neg_abs_le b]
  have hxa0 : 0 < x + a := by linarith
  have hxb0 : 0 < x + b := by linarith
  have hga := logGamma_stirling_error (x + a) hxa
  have hgb := logGamma_stirling_error (x + b) hxb
  have hsa := logGammaMain_shift_error x a (by linarith) (by linarith)
  have hsb := logGammaMain_shift_error x b (by linarith) (by linarith)
  have hea : 8 / (x + a) ≤ 16 / x := by
    apply (div_le_div_iff₀ hxa0 hx0).2
    linarith [neg_abs_le a]
  have heb : 8 / (x + b) ≤ 16 / x := by
    apply (div_le_div_iff₀ hxb0 hx0).2
    linarith [neg_abs_le b]
  rw [abs_le] at hga hgb hsa hsb ⊢
  unfold gammaRatioLogBound
  simp only [div_eq_mul_inv] at hga hgb hsa hsb hea heb ⊢
  constructor <;> nlinarith

/-- The exact exponential identity for the normalized Gamma ratio. -/
theorem exp_logGamma_ratio (x a b : ℝ)
    (hx : 0 < x) (ha : 0 < x + a) (hb : 0 < x + b) :
    exp (log (Gamma (x + a)) - log (Gamma (x + b)) - (a - b) * log x) =
      Gamma (x + a) / (Gamma (x + b) * Real.rpow x (a - b)) := by
  rw [exp_sub, exp_sub, exp_log (Gamma_pos_of_pos ha),
    exp_log (Gamma_pos_of_pos hb), div_div, Real.rpow_eq_pow,
    Real.rpow_def_of_pos hx, mul_comm (a - b) (log x)]

/-- Quantified fixed-shift Gamma ratio estimate, for arbitrary real shifts. -/
theorem gamma_ratio_relative_error (a b : ℝ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |Gamma (x + a) / (Gamma (x + b) * Real.rpow x (a - b)) - 1| ≤ C / x := by
  let B := gammaRatioLogBound a b
  have hB : 0 < B := by
    dsimp [B, gammaRatioLogBound]
    positivity
  refine ⟨2 * B, max (max (2 * |a| + 4) (2 * |b| + 4)) B,
    by positivity, hB.trans_le (le_max_right _ _), ?_⟩
  intro x hx
  have ha : 2 * |a| + 4 ≤ x :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hb : 2 * |b| + 4 ≤ x :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hBx : B ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := hB.trans_le hBx
  have hxa : 0 < x + a := by linarith [neg_abs_le a, abs_nonneg a]
  have hxb : 0 < x + b := by linarith [neg_abs_le b, abs_nonneg b]
  have hlog := logGamma_ratio_error x a b ha hb
  have hsmall : |log (Gamma (x + a)) - log (Gamma (x + b)) - (a - b) * log x| ≤ 1 :=
    hlog.trans ((div_le_one hx0).2 hBx)
  have hexp := Real.abs_exp_sub_one_le hsmall
  rw [exp_logGamma_ratio x a b hx0 hxa hxb] at hexp
  calc
    _ ≤ 2 * |log (Gamma (x + a)) - log (Gamma (x + b)) - (a - b) * log x| := hexp
    _ ≤ 2 * (B / x) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (2 * B) / x := by ring

end WP.Analysis
