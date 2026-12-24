import Papers.WP.Proof.Probability.FinitePoissonSums
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem poissonMeasure_sizeBias (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure r {n + 1} =
      (r : ℝ≥0∞) * poissonMeasure r {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  have hr : ((n + 1 : ℕ) : ℝ) *
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have h := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)),
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_natCast,
    ENNReal.ofReal_coe_nnreal] at h
  exact h

theorem poissonMeasure_weighted_singleton (r a : ℝ≥0) (n : ℕ) :
    poissonMeasure r {n} * (a : ℝ≥0∞) ^ n =
      ENNReal.ofReal (Real.exp ((r : ℝ) * ((a : ℝ) - 1))) * poissonMeasure (r * a) {n} := by
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  have hr : (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * (a : ℝ) ^ n =
      Real.exp ((r : ℝ) * ((a : ℝ) - 1)) *
        (Real.exp (-((r : ℝ) * (a : ℝ))) * ((r : ℝ) * (a : ℝ)) ^ n / (n.factorial : ℝ)) := by
    calc
      _ = Real.exp (-(r : ℝ)) * ((r : ℝ) * (a : ℝ)) ^ n / (n.factorial : ℝ) := by
        rw [mul_pow]; ring
      _ = (Real.exp ((r : ℝ) * ((a : ℝ) - 1)) *
          Real.exp (-((r : ℝ) * (a : ℝ)))) *
          ((r : ℝ) * (a : ℝ)) ^ n / (n.factorial : ℝ) := by
        rw [← Real.exp_add]
        congr 3
        ring
      _ = _ := by ring
  have h := congrArg ENNReal.ofReal hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
    (n.factorial : ℝ)), ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_pow a.coe_nonneg, ENNReal.ofReal_coe_nnreal] at h
  simpa only [NNReal.coe_mul] using h

theorem poissonMeasure_generatingFunction (r a : ℝ≥0) :
    (∑' n : ℕ, poissonMeasure r {n} * (a : ℝ≥0∞) ^ n) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * ((a : ℝ) - 1))) := by
  simp_rw [poissonMeasure_weighted_singleton]
  rw [ENNReal.tsum_mul_left]
  have hsum : (∑' n : ℕ, poissonMeasure (r * a) {n}) = 1 := by
    have h := lintegral_countable' (μ := poissonMeasure (r * a)) (fun _ : ℕ => (1 : ℝ≥0∞))
    simpa using h.symm
  rw [hsum, mul_one]

theorem poissonMeasure_sizeBias_generatingFunction (r a : ℝ≥0) :
    (∑' n : ℕ, (n + 1 : ℕ) * poissonMeasure r {n + 1} * (a : ℝ≥0∞) ^ n) =
      (r : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((r : ℝ) * ((a : ℝ) - 1))) := by
  simp_rw [poissonMeasure_sizeBias, mul_assoc]
  rw [ENNReal.tsum_mul_left, poissonMeasure_generatingFunction]

end WP.Probability
