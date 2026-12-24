import Papers.WP.Proof.Spectral.Funnel.PrimitiveBlocks.Repetitions
import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Logarithm

/-! OWN reuse of the exact full-repetition logarithm estimate, with the
source numerator, both orientations and every n+1 retained. No finite cutoff
or presumed noncompact orbital integrability is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelCompact
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.WaistLog Real

private theorem real_repetition_majorant (a x : ℝ) (hx : 0 < x) (n : ℕ) :
    positiveRepetitionTerm a x n ≤
      2 * ((x + 1 / ((n + 1 : ℕ) : ℝ)) * (exp (-a * x)) ^ (n + 1)) := by
  have hb := repetition_reciprocal_bound x hx n
  have he : (exp (-a * x)) ^ (n + 1) = exp (-a * (((n + 1 : ℕ) : ℝ) * x)) := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [he]
  calc
    _ = 2 * (x / (1 - exp (-((n + 1 : ℕ) : ℝ) * x))) *
        exp (-a * (((n + 1 : ℕ) : ℝ) * x)) := by unfold positiveRepetitionTerm; ring
    _ ≤ 2 * (x + 1 / ((n + 1 : ℕ) : ℝ)) * exp (-a * (((n + 1 : ℕ) : ℝ) * x)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (exp_pos _).le
    _ = _ := by ring

theorem short_period_repetition_logarithmic (a x : ℝ) (ha : 0 < a) (hx : 0 < x) (hx1 : x ≤ 1) :
    Summable (positiveRepetitionTerm a x) ∧
      (∑' n : ℕ, positiveRepetitionTerm a x n) ≤ waistLogConstant a 1 * (1 + |log x|) := by
  have hq0 : 0 ≤ exp (-a * x) := (exp_pos _).le
  have hq1 : exp (-a * x) < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hm := (logarithmic_majorant_sum x (exp (-a * x)) hq0 hq1).mul_left 2
  have hs := hm.summable.of_nonneg_of_le (positive_repetition_term_nonneg hx)
    (real_repetition_majorant a x hx)
  refine ⟨hs, ?_⟩
  have hle := hs.tsum_le_tsum (real_repetition_majorant a x hx) hm.summable
  rw [hm.tsum_eq] at hle
  exact hle.trans (logarithmic_scalar_bound a 1 x ha hx hx1)

theorem long_period_repetition_exponential (a b x : ℝ) (hb : 1 < b) (hba : b < a)
    (hx : 1 ≤ x) : Summable (positiveRepetitionTerm a x) ∧
      (∑' n : ℕ, positiveRepetitionTerm a x n) ≤ (8 / (a - b)) * exp (-b * x) := by
  have hlog : log 2 < 1 := by
    apply log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2) |>.2
    have he := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    norm_num at he
    exact he
  have hbx : 1 ≤ b * x := by nlinarith
  exact positive_repetition_sum (by linarith) hba (by linarith)
    (hlog.le.trans hx) (hlog.le.trans hbx)

end WP.V5.Spectral.FunnelCompact
