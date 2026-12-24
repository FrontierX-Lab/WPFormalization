import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactDescent
import Mathlib.Analysis.Analytic.OfScalars

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.V5.Task2.HigherOrder.Remaining FormalMultilinearSeries
open scoped NNReal ENNReal

theorem seriesValue_eq_ofScalars (f : PowerSeries ℝ) :
    seriesValue f = (ofScalars ℝ (fun n => PowerSeries.coeff n f)).sum := by
  funext t
  change seriesValue f t = ofScalarsSum (fun n => PowerSeries.coeff n f) t
  rw [ofScalars_sum_eq]
  rfl

theorem geometric_series_analytic (f : PowerSeries ℝ) (C B : ℝ) (_hC : 0 < C) (hB : 0 < B)
    (hbound : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C*B^n) :
    AnalyticOnNhd ℝ (seriesValue f) (Metric.ball 0 B⁻¹) ∧
      ∀ t : ℝ, |t| < B⁻¹ → Summable (fun n : ℕ => PowerSeries.coeff n f*t^n) := by
  let r : ℝ≥0 := ⟨B⁻¹,inv_nonneg.mpr hB.le⟩
  have hrad : (r : ℝ≥0∞) ≤ (ofScalars ℝ (fun n => PowerSeries.coeff n f)).radius := by
    apply le_radius_of_bound _ C
    intro n
    rw [ofScalars_norm]
    calc
      ‖PowerSeries.coeff n f‖*(r : ℝ)^n ≤ (C*B^n)*(r : ℝ)^n :=
        mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg r.coe_nonneg n)
      _ = C := by change C*B^n*(B⁻¹)^n=C; rw [mul_assoc,←mul_pow,mul_inv_cancel₀ hB.ne',one_pow,mul_one]
  have hr : (0 : ℝ≥0∞) < r := by exact_mod_cast inv_pos.mpr hB
  have hf := ((ofScalars ℝ (fun n => PowerSeries.coeff n f)).hasFPowerSeriesOnBall (hr.trans_le hrad)).mono hr hrad
  constructor
  · rw [seriesValue_eq_ofScalars]
    intro t ht
    apply hf.analyticAt_of_mem
    rw [Metric.mem_eball,edist_lt_coe]
    exact_mod_cast ht
  · intro t ht
    have hbt : B*|t| < 1 := by
      simpa only [mul_inv_cancel₀ hB.ne'] using mul_lt_mul_of_pos_left ht hB
    have hsum := (summable_geometric_of_lt_one (mul_nonneg hB.le (abs_nonneg t)) hbt).mul_left C
    apply Summable.of_norm_bounded hsum
    intro n
    calc
      ‖PowerSeries.coeff n f*t^n‖ = ‖PowerSeries.coeff n f‖*|t|^n := by simp [norm_mul,Real.norm_eq_abs]
      _ ≤ (C*B^n)*|t|^n := mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (abs_nonneg t) n)
      _ = C*(B*|t|)^n := by rw [mul_pow]; ring

end WP.V5.PolynomialCertificate.Completion
