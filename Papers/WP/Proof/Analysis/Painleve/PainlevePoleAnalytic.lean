import Papers.WP.Proof.Analysis.Painleve.PainlevePoleCoefficients
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalAnalytic

noncomputable section
namespace WP.Analysis.PainlevePole
open FormalMultilinearSeries
open scoped NNReal ENNReal

def radius (p c : ℂ) : ℝ≥0 :=
  ⟨(4 * scale p c)⁻¹, by have := scale_pos p c; positivity⟩

theorem radius_pos (p c : ℂ) : 0 < radius p c := by
  change 0 < (4 * scale p c)⁻¹
  have := scale_pos p c
  positivity

theorem radius_le (p c : ℂ) :
    (radius p c : ℝ≥0∞) ≤ (ofScalars ℂ (coefficient p c)).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ (scale p c)
  intro n
  rw [ofScalars_norm]
  calc
    _ ≤ (scale p c * (4 * scale p c) ^ n) * (radius p c : ℝ) ^ n := by
      gcongr
      exact coefficient_norm_le p c n
    _ = scale p c := by
      change scale p c * (4 * scale p c) ^ n * ((4 * scale p c)⁻¹) ^ n = _
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (by have := scale_pos p c; positivity),
        one_pow, mul_one]

/-- The actual analytic regular part of the pole chart, centered at `p`. -/
def regular (p c z : ℂ) : ℂ :=
  (ofScalars ℂ (coefficient p c)).sum (z - p)

theorem regular_eq_tsum (p c z : ℂ) :
    regular p c z = ∑' n, coefficient p c n * (z - p) ^ n := by
  exact tsum_congr fun n => by simp [smul_eq_mul, mul_comm]

theorem regular_hasFPowerSeriesOnBall (p c : ℂ) :
    HasFPowerSeriesOnBall (regular p c) (ofScalars ℂ (coefficient p c)) p
      (radius p c : ℝ≥0∞) := by
  have hr : (0 : ℝ≥0∞) < radius p c := by exact_mod_cast radius_pos p c
  have h := (ofScalars ℂ (coefficient p c)).hasFPowerSeriesOnBall
    (hr.trans_le (radius_le p c))
  change HasFPowerSeriesOnBall (fun z =>
    (ofScalars ℂ (coefficient p c)).sum (z - p)) _ _ _
  simpa only [zero_add] using (h.mono hr (radius_le p c)).comp_sub p

theorem regular_analytic (p c : ℂ) :
    AnalyticOnNhd ℂ (regular p c) (Metric.ball p (radius p c)) := by
  intro z hz
  apply (regular_hasFPowerSeriesOnBall p c).analyticAt_of_mem
  rw [Metric.mem_eball, edist_lt_coe]
  exact_mod_cast hz

@[simp] theorem regular_value (p c : ℂ) : regular p c p = 0 := by
  change ofScalarsSum (coefficient p c) (p - p) = 0
  rw [sub_self, ofScalarsSum_zero]
  simp

@[simp] theorem regular_deriv_value (p c : ℂ) : deriv (regular p c) p = 0 := by
  have h := (regular_hasFPowerSeriesOnBall p c).hasFPowerSeriesAt.deriv
  simpa [ofScalars_apply_eq] using h

theorem regular_deriv_series (p c : ℂ) :
    HasFPowerSeriesOnBall (deriv (regular p c))
      (ofScalars ℂ (fun n => (n + 1 : ℂ) * coefficient p c (n + 1))) p
      (radius p c : ℝ≥0∞) :=
  PainleveLocal.hasFPowerSeriesOnBall_deriv (regular_hasFPowerSeriesOnBall p c)

theorem regular_second_deriv_series (p c : ℂ) :
    HasFPowerSeriesOnBall (deriv (deriv (regular p c)))
      (ofScalars ℂ (fun n => ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) *
        coefficient p c (n + 2))) p (radius p c : ℝ≥0∞) := by
  convert PainleveLocal.hasFPowerSeriesOnBall_deriv (regular_deriv_series p c) using 1
  congr 1
  funext n
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem regular_hasSum {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c)) :
    HasSum (fun n => coefficient p c n * (z - p) ^ n) (regular p c z) := by
  have hh : z - p ∈ Metric.eball (0 : ℂ) (radius p c : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have h := (regular_hasFPowerSeriesOnBall p c).hasSum hh
  simpa only [ofScalars_apply_eq, smul_eq_mul, add_sub_cancel] using h

theorem regular_summable_norm {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c)) :
    Summable (fun n => ‖coefficient p c n * (z - p) ^ n‖) := by
  have hh : z - p ∈ Metric.eball (0 : ℂ) (radius p c : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have hmem : z - p ∈ Metric.eball (0 : ℂ) (ofScalars ℂ (coefficient p c)).radius :=
    lt_of_lt_of_le hh (radius_le p c)
  simpa only [ofScalars_apply_eq, smul_eq_mul] using
    (ofScalars ℂ (coefficient p c)).summable_norm_apply hmem

theorem convolution_hasSum {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c)) :
    HasSum (fun n => (∑ j : Fin (n + 1),
      coefficient p c j * coefficient p c (n - j)) * (z - p) ^ n)
      (regular p c z ^ 2) := by
  have hs := regular_summable_norm hz
  have h := hasSum_sum_range_mul_of_summable_norm hs hs
  rw [(regular_hasSum hz).tsum_eq] at h
  convert h using 1
  · funext n
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => coefficient p c j * coefficient p c (n - j)) (n + 1),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn]
  · ring

end WP.Analysis.PainlevePole
