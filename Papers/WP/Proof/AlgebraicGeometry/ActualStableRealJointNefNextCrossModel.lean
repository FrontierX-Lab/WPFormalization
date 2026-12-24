import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBase

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

structure CrossModel (T : ℝ → ℕ → ℝ) : Prop where
  poly : ∀ m, ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧
    ∀ p : ℝ, T p m = ∑ i ∈ Finset.range (m + 1), c i * p ^ i
  conv : ∀ (p q : ℝ) (m : ℕ), 0 ≤ p → 0 ≤ q →
    (∑ i ∈ Finset.range (m + 1), T p i * T q (m - i)) = T (p + q) m

namespace CrossModel

variable {T : ℝ → ℕ → ℝ} (L : CrossModel T)
include L

theorem nonneg {p : ℝ} (hp : 0 ≤ p) (m : ℕ) : 0 ≤ T p m := by
  obtain ⟨c, hc, he⟩ := L.poly m
  rw [he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (pow_nonneg hp i)

theorem mono {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q) (m : ℕ) : T p m ≤ T q m := by
  obtain ⟨c, hc, he⟩ := L.poly m
  rw [he, he]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp hq i) (hc i)

theorem shrink {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hu : s ≤ 1) (m : ℕ) :
    (1 - s * m) * T p m ≤ T (p * (1 - s)) m := by
  obtain ⟨c, hc, he⟩ := L.poly m
  rw [he, he, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hm : (i : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : 1 - s * m ≤ (1 - s) ^ i := by
    rw [sub_eq_add_neg 1 s]
    exact le_trans (by nlinarith) (one_add_mul_le_pow (by linarith : -2 ≤ -s) i)
  rw [mul_pow, ← mul_assoc (c i) (p ^ i), mul_comm (1 - s * m)]
  exact mul_le_mul_of_nonneg_left hn (mul_nonneg (hc i) (pow_nonneg hp i))

theorem expand {p s : ℝ} (hp : 0 ≤ p) (hs : 1 ≤ s) (m : ℕ) :
    T (p * s) m ≤ s ^ m * T p m := by
  obtain ⟨c, hc, he⟩ := L.poly m
  rw [he, he, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_pow, ← mul_assoc, mul_comm (s ^ m)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (mul_nonneg (hc i) (pow_nonneg hp i))

end CrossModel

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
