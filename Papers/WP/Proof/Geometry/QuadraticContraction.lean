import Papers.WP.Proof.Geometry.DiagonalConjugacyIteration

noncomputable section
open Set Filter
open scoped Topology

namespace WP.Geometry.HyperbolicMargulis

/-- A quadratic recurrence contracts geometrically when its initial value
lies inside the explicit basin. No convergence is postulated. -/
theorem quadratic_geometric_bound (x : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hstep : ∀ n, |x (n + 1)| ≤ k * (1 + |x n|) * |x n|)
    (hq : k * (1 + |x 0|) ≤ 1) (n : ℕ) :
    |x n| ≤ (k * (1 + |x 0|)) ^ n * |x 0| := by
  let q := k * (1 + |x 0|)
  have hq0 : 0 ≤ q := mul_nonneg hk (by positivity)
  have hq1 : q ≤ 1 := hq
  induction n with
  | zero => simp
  | succ n hn =>
    have hbound : |x n| ≤ |x 0| := hn.trans (by
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq0 hq1))
    calc
      |x (n + 1)| ≤ k * (1 + |x n|) * |x n| := hstep n
      _ ≤ q * |x n| := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hk) (abs_nonneg _)
      _ ≤ q * (q ^ n * |x 0|) := mul_le_mul_of_nonneg_left hn hq0
      _ = q ^ (n + 1) * |x 0| := by ring

theorem quadratic_tendsto_zero (x : ℕ → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hstep : ∀ n, |x (n + 1)| ≤ k * (1 + |x n|) * |x n|)
    (hq : k * (1 + |x 0|) < 1) : Tendsto x atTop (𝓝 0) := by
  have hq0 : 0 ≤ k * (1 + |x 0|) := mul_nonneg hk (by positivity)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const |x 0|
  apply squeeze_zero_norm
  · intro n
    simpa only [Real.norm_eq_abs] using quadratic_geometric_bound x k hk hstep hq.le n
  · simpa using ht

/-- A linear contraction, with an arbitrary first value, tends to zero. -/
theorem linear_contraction_tendsto_zero (x : ℕ → ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hstep : ∀ n, |x (n + 1)| ≤ r * |x n|) :
    Tendsto x atTop (𝓝 0) := by
  have hbound (n : ℕ) : |x n| ≤ r ^ n * |x 0| := by
    induction n with
    | zero => simp
    | succ n hn =>
      calc
        |x (n + 1)| ≤ r * |x n| := hstep n
        _ ≤ r * (r ^ n * |x 0|) := mul_le_mul_of_nonneg_left hn hr0
        _ = r ^ (n + 1) * |x 0| := by ring
  apply squeeze_zero_norm
  · intro n
    simpa only [Real.norm_eq_abs] using hbound n
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const |x 0|

end WP.Geometry.HyperbolicMargulis
