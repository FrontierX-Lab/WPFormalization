import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossRows

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

def crossSecond (F : ℕ → ℝ) (i : ℕ) := F (i + 1) - 2 * F i + F (i - 1)

def crossRamp (c i : ℕ) := ((i - c : ℕ) : ℝ)

def crossGreen (k l i : ℕ) := crossRamp 1 i - crossRamp k i - crossRamp l i

theorem cross_ramp_sum (F : ℕ → ℝ) {b c : ℕ} (hc : 1 ≤ c) (hb : c ≤ b) :
    ∑ i ∈ Finset.Icc 2 b, crossRamp c i * crossSecond F i =
      (b - c : ℝ) * (F (b + 1) - F b) - F b + F c := by
  have he : ∑ i ∈ Finset.Icc (c + 1) b, crossRamp c i * crossSecond F i =
      ∑ i ∈ Finset.Icc 2 b, crossRamp c i * crossSecond F i := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) ?_
    intro i hi hn
    rw [Finset.mem_Icc] at hi hn
    rw [crossRamp, Nat.sub_eq_zero_of_le (by omega : i ≤ c), Nat.cast_zero, zero_mul]
  rw [← he]
  clear he
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega : c + 1 ≤ b + 1), ih,
      crossRamp, Nat.cast_sub (by omega), crossSecond, Nat.add_sub_cancel]
    push_cast
    ring

theorem cross_green_sum (F : ℕ → ℝ) {N k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (he : k + l = N) :
    ∑ i ∈ Finset.Icc 2 (N - 2), crossGreen k l i * crossSecond F i =
      F 1 + F (N - 1) - F k - F l := by
  simp only [crossGreen, sub_mul, Finset.sum_sub_distrib]
  rw [cross_ramp_sum F le_rfl (by omega), cross_ramp_sum F (by omega : 1 ≤ k) (by omega),
    cross_ramp_sum F (by omega : 1 ≤ l) (by omega), show N - 2 + 1 = N - 1 by omega,
    Nat.cast_sub (by omega : 2 ≤ N)]
  have h : (k : ℝ) + l = N := by exact_mod_cast he
  rw [← h]
  push_cast
  ring

theorem cross_green_weight {N k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l = N) :
    CrossWeight N (crossGreen k l) := by
  intro i hi
  rw [Finset.mem_Icc] at hi
  have h : i - k + (i - l) ≤ i - 1 := by omega
  have h' : i - 1 ≤ N - i - 1 + (i - k + (i - l)) := by omega
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr h
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h'
  rw [Nat.cast_add] at h₀
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N - i),
    Nat.cast_one] at h₁
  unfold crossGreen crossRamp
  have h₂ : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · linarith
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (i - k), Nat.cast_nonneg (α := ℝ) (i - l)]
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
