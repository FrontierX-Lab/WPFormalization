import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelUnitBound
import Papers.WP.Proof.Analysis.Taylor

/-! A genuine holomorphic Borel germ for the normalized CCH recurrence.
This module constructs only the disk germ, not its slit continuation or
the complete CCH representation package. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open FormalMultilinearSeries
open scoped ENNReal NNReal

def borelSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  ofScalars ℂ (fun n => (coefficient n : ℂ))

lemma coefficient_complex_norm_bound (n : ℕ) :
    ‖(coefficient n : ℂ)‖ ≤ (2:ℝ)^n := by
  rw [Complex.norm_ratCast]
  exact_mod_cast coefficient_geometric_bound n

lemma coefficient_complex_norm_le_one (n : ℕ) :
    ‖(coefficient n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_ratCast]
  exact_mod_cast coefficient_uniform_bound n

lemma borelSeries_radius_lower : (1:ℝ≥0∞) ≤ borelSeries.radius := by
  have hr : ((1:ℝ≥0):ℝ≥0∞) = (1:ℝ≥0∞) := by norm_num
  rw [← hr]
  apply FormalMultilinearSeries.le_radius_of_bound borelSeries 1
  intro n
  change ‖borelSeries n‖*(1:ℝ)^n ≤ 1
  simpa [borelSeries, ofScalars_norm] using coefficient_complex_norm_le_one n

def H : ℂ → ℂ := borelSeries.sum

lemma H_eq_tsum (p : ℂ) : H p = ∑' n : ℕ, (coefficient n : ℂ)*p^n := by
  exact tsum_congr fun n => by simp [borelSeries, smul_eq_mul, mul_comm]

lemma H_hasFPowerSeriesOnBall : HasFPowerSeriesOnBall H borelSeries 0 (1:ℝ≥0∞) := by
  have hp : (0:ℝ≥0∞) < 1 := by norm_num
  exact (borelSeries.hasFPowerSeriesOnBall (hp.trans_le borelSeries_radius_lower)).mono
    hp borelSeries_radius_lower

lemma H_analytic : AnalyticOnNhd ℂ H (Metric.ball (0:ℂ) (1)) := by
  intro p hp
  apply H_hasFPowerSeriesOnBall.analyticAt_of_mem
  have hr : ENNReal.ofReal (1:ℝ) = (1:ℝ≥0∞) := by
    norm_num
  rw [← hr, Metric.mem_eball, edist_lt_ofReal]
  exact hp

lemma H_hasSum {p : ℂ} (hp : ‖p‖ < 1) :
    HasSum (fun n : ℕ => (coefficient n : ℂ)*p^n) (H p) := by
  have hm : p ∈ Metric.eball (0:ℂ) (1:ℝ≥0∞) := by
    have hr : ENNReal.ofReal (1:ℝ) = (1:ℝ≥0∞) := by
      norm_num
    rw [← hr, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    exact hp
  simpa only [borelSeries, ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using
    H_hasFPowerSeriesOnBall.hasSum hm

lemma H_coefficient (n : ℕ) : WP.coeff H n = (coefficient n : ℂ) := by
  have hj := H_hasFPowerSeriesOnBall.factorial_smul (1:ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hj
  have he : iteratedDeriv n H 0 = (n.factorial:ℂ)*(coefficient n:ℂ) := by
    simpa only [borelSeries, ofScalars_apply_eq, Pi.one_apply, one_pow, one_smul,
      nsmul_eq_mul, smul_eq_mul, mul_one] using hj.symm
  rw [WP.coeff, he]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma H_initial_coefficients : WP.coeff H 0 = 0 ∧ WP.coeff H 1 = 0 ∧
    WP.coeff H 2 = 0 ∧ WP.coeff H 3 = -196/1875 := by
  rcases coefficient_initial with ⟨h1,h2,h3⟩
  simp only [H_coefficient, coefficient_zero, h1, h2, h3]
  norm_num

end WP.Analysis.PainleveBorel
