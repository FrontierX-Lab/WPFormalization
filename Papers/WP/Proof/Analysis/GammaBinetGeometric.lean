import Mathlib.Tactic

/-!
# Finite geometric remainder for the Binet partial fractions

The estimate is elementary real algebra. No Gamma identity, analytic series,
or unproved input is used.
-/

noncomputable section
namespace WP.Analysis

/-- The exact remainder after `m` terms in a Binet partial fraction. -/
theorem binet_fraction_geometric_remainder (t a : ℝ) (ha : 0 < a) (m : ℕ) :
    2 / (t ^ 2 + a ^ 2) -
      ∑ k ∈ Finset.range m, (2 * (-1 : ℝ) ^ k * t ^ (2 * k) / a ^ (2 * k + 2)) =
    (-1 : ℝ) ^ m * 2 * t ^ (2 * m) / (a ^ (2 * m) * (t ^ 2 + a ^ 2)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hd : t ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (by positivity)
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih]
      simp only [Nat.mul_add, Nat.mul_one, pow_succ]
      field_simp
      ring

/-- The absolute finite geometric remainder is bounded by the first omitted
term, uniformly for every nonnegative `t` and positive `a`. -/
theorem abs_binet_fraction_geometric_remainder_le (t a : ℝ) (ht : 0 ≤ t)
    (ha : 0 < a) (m : ℕ) :
    |2 / (t ^ 2 + a ^ 2) -
      ∑ k ∈ Finset.range m, (2 * (-1 : ℝ) ^ k * t ^ (2 * k) / a ^ (2 * k + 2))| ≤
      2 * t ^ (2 * m) / a ^ (2 * m + 2) := by
  rw [binet_fraction_geometric_remainder t a ha m]
  have hpow : 0 ≤ t ^ (2 * m) := pow_nonneg ht _
  have hd : 0 < a ^ (2 * m) * (t ^ 2 + a ^ 2) := by positivity
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hpow, abs_of_pos hd, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_left (by positivity)
  · positivity
  · rw [pow_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (pow_nonneg ha.le _)

end WP.Analysis
