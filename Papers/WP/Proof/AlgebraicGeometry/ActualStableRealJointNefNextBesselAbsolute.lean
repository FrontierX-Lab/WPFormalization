import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselTheta

/-! An absolute bound for the second kernel and its alternating coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def u (n : ℕ) := |cf n (K 2)|

theorem u_nonneg (n : ℕ) : 0 ≤ u n := abs_nonneg _

theorem u_zero : u 0 = 1 := by rw [u, K_zero, abs_one]

theorem u_coeff (j : ℕ) : u j =
    (Real.pi ^ 2 / 2) ^ j * oddFactorial 2 / ((j.factorial : ℝ) * oddFactorial (2 + j)) := by
  rw [u, K_coeff, abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

theorem K_sign (j : ℕ) : cf j (K 2) = (-1 : ℝ) ^ j * u j := by
  rw [K_coeff, u_coeff, ← neg_one_mul (Real.pi ^ 2 / 2), mul_pow]
  ring

theorem u_step (j : ℕ) :
    u (j + 1) = Real.pi ^ 2 / (2 * ((j : ℝ) + 1) * (2 * j + 7)) * u j := by
  rw [u_coeff, u_coeff, Nat.factorial_succ, pow_succ, ← add_assoc,
    oddFactorial_succ (2 + j)]
  have := odd_pos (2 + j)
  push_cast
  field_simp
  ring

theorem u_one : u 1 ≤ 0.705 := by
  rw [u_step 0, u_zero]
  norm_num
  linarith [pi_sq]

theorem u_two : u 2 ≤ 0.194 := by
  rw [u_step 1]
  have h : Real.pi ^ 2 / (2 * ((1 : ℕ) + 1 : ℝ) * (2 * (1 : ℕ) + 7)) ≤ 0.275 := by
    norm_num
    linarith [pi_sq]
  exact (mul_le_mul h u_one (u_nonneg _) (by norm_num)).trans (by norm_num)

theorem u_le (j : ℕ) : u (j + 1) ≤ u j := by
  rw [u_step]
  apply mul_le_of_le_one_left (u_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_sq, Nat.cast_nonneg (α := ℝ) j]

theorem u_tail {j : ℕ} (hj : 2 ≤ j) : u (j + 1) ≤ 0.15 * u j := by
  rw [u_step]
  apply mul_le_mul_of_nonneg_right _ (u_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith [pi_sq]

theorem u_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), |cf j (K 2)|) ≤ 1.94 := by
  change (∑ j ∈ Finset.range (n + 1), u j) ≤ 1.94
  by_cases hn : n < 2
  · interval_cases n <;> norm_num [Finset.sum_range_succ, u_zero]
    linarith [u_one]
  suffices (∑ j ∈ Finset.range (n + 1), u j) + 0.19 * u n ≤ 1.94 by
    linarith [u_nonneg n]
  replace hn := le_of_not_gt hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ, u_zero]
    linarith [u_one, u_two]
  | succ j hj ih =>
    rw [Finset.sum_range_succ]
    linarith [u_tail hj, u_nonneg j]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
