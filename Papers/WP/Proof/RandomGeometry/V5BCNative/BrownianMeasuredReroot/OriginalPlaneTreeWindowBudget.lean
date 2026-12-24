import Mathlib

/-! A summable allocation for the localization indices and the dyadic scale. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Window

def share (q : ℝ) (i : ℕ) := (1 - q) * q ^ i

theorem share_sum {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    (∑ i ∈ range n, share q i) ≤ 1 := by
  simp only [share, ← Finset.mul_sum]
  rw [mul_comm, geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq _)

def baseWeight (a k : ℕ) := share (1 / 2) a * share (1 / 2) k / 2

theorem baseWeight_pos (a k : ℕ) : 0 < baseWeight a k := by
  unfold baseWeight share
  norm_num

def budget (q : ℕ → ℕ → ℝ) (a k j : ℕ) := baseWeight a k * share (q a k) j

theorem budget_sum {q : ℕ → ℕ → ℝ} (hq : ∀ a k, 0 ≤ q a k) (n : ℕ) :
    (∑ a ∈ range n, ∑ k ∈ range n, ∑ j ∈ range n, budget q a k j) ≤ 1 / 2 := by
  calc
    _ ≤ ∑ a ∈ range n, ∑ k ∈ range n, baseWeight a k := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => ?_
      unfold budget
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (baseWeight_pos a k).le (share_sum (hq a k) n)
    _ ≤ _ := by
      have h := share_sum (show (0 : ℝ) ≤ 1 / 2 by norm_num) n
      have g : 0 ≤ ∑ i ∈ range n, share (1 / 2) i := by
        refine Finset.sum_nonneg fun i _ => ?_
        unfold share
        norm_num
      simp only [baseWeight, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right g h).trans h) (by norm_num)

theorem split_ratio {K r b : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ q d H : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < d ∧ d < 1 ∧ 0 < H ∧
      ∀ j : ℕ, K * r^j ≤ b * share q j * (H * d^j) := by
  let d := (1 + r) / 2
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < 1 := by unfold d; linarith
  have hrd : r < d := by unfold d; linarith
  let q := r / d
  have hq : 0 ≤ q := div_nonneg hr hd.le
  have hq' : q < 1 := (div_lt_one hd).mpr hrd
  have h : 0 < b * (1 - q) := mul_pos hb (sub_pos.mpr hq')
  refine ⟨q, d, (|K| + 1) / (b * (1 - q)), hq, hq', hd, hd', by positivity, ?_⟩
  intro j
  calc
    _ ≤ (|K| + 1) * r ^ j :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (pow_nonneg hr _)
    _ = _ := by
      rw [share, show r = q * d by exact (div_mul_cancel₀ r hd.ne').symm, mul_pow]
      have : 0 < 1 - q := sub_pos.mpr hq'
      field_simp

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Window
