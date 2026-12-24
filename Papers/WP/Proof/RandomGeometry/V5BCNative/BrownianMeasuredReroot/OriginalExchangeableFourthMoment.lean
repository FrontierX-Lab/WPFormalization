import Mathlib

/-! Fourth moments of an exchangeable block with total sum minus one.
Pairing a sample with a transposition compares the fourth and second
moments without computing the pointwise joint probabilities. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
namespace Exchangeable

open Finset

variable {W ι : Type*} [DecidableEq ι]
variable [Fintype ι] (a : ι → ℝ) (f : W → ι → ℝ)

def block (w : W) : ℝ := ∑ i, a i * f w i

omit [Fintype ι] in
private theorem transposed_difference (i j k : ι) (x : ι → ℝ) :
    x k - x (Equiv.swap i j k) =
      (if i = k then x i - x j else 0) - (if j = k then x i - x j else 0) := by
  by_cases h : i = k
  · subst k
    by_cases he : j = i
    · subst j
      simp
    simp [he]
  by_cases h' : j = k
  · subst k
    simp [h, sub_eq_add_neg, add_comm]
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm h')]
  simp [h, h']

private theorem difference (i j : ι) (e : W ≃ W)
    (he : ∀ w k, f (e w) k = f w (Equiv.swap i j k)) (w : W) :
    block a f w - block a f (e w) = (a i - a j) * (f w i - f w j) := by
  unfold block
  rw [← sum_sub_distrib]
  simp_rw [he, ← mul_sub, transposed_difference i j _ (f w), mul_sub, mul_ite, mul_zero,
    sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ _), sub_mul]
  ring

private theorem cubic_bound {x y d r : ℝ} (hd : |d| ≤ 2)
    (hr : r ≤ 1) (h : x - y = r * d) :
    (x ^ 3 - y ^ 3) * d ≤ 6 * x ^ 2 + 6 * y ^ 2 := by
  have h₂ : d ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
    norm_num at h
    exact h
  have h₃ : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  calc
    _ = (x - y) * d * (x ^ 2 + x * y + y ^ 2) := by ring
    _ = (r * d ^ 2) * (x ^ 2 + x * y + y ^ 2) := by rw [h]; ring
    _ ≤ d ^ 2 * (x ^ 2 + x * y + y ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hr) h₃
    _ ≤ 4 * (x ^ 2 + x * y + y ^ 2) := mul_le_mul_of_nonneg_right h₂ h₃
    _ ≤ _ := by nlinarith [sq_nonneg (x - y)]

variable [Fintype W]

theorem paired (hf : ∀ w i, |f w i| ≤ 1)
    (ha : ∀ i, a i ∈ Set.Icc 0 1) (i j : ι) (e : W ≃ W)
    (he : ∀ w k, f (e w) k = f w (Equiv.swap i j k)) :
    ∑ w, block a f w ^ 3 * (f w i - f w j) ≤ ∑ w, 6 * block a f w ^ 2 := by
  let g (w : W) := block a f w ^ 3 * (f w i - f w j)
  let b (w : W) := 6 * block a f w ^ 2
  have h (w : W) : g w + g (e w) ≤ b w + b (e w) := by
    dsimp [g, b]
    rw [he w i, he w j, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← neg_sub (f w i), mul_neg, ← sub_eq_add_neg, ← sub_mul]
    refine cubic_bound ?_ ?_ (difference a f i j e he w)
    · exact (abs_sub _ _).trans ((add_le_add (hf w i) (hf w j)).trans (by norm_num))
    exact (sub_le_self _ (ha j).1).trans (ha i).2
  have hsum := Finset.sum_le_sum (s := univ) (fun w _ => h w)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e g, Equiv.sum_comp e b] at hsum
  change (∑ w, g w) ≤ ∑ w, b w
  linarith only [hsum]

private theorem fourth_gain {n k x : ℝ} (hn : 1 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n) :
    n * (x ^ 4 - 169 * k ^ 2) ≤
      4 * (x ^ 3 * (n * x + k) - k * n * (6 * x ^ 2)) := by
  have h₀ := mul_nonneg hk (sq_nonneg (x ^ 2 + x))
  have h₁ := mul_nonneg (sub_nonneg.mpr hkn) (pow_nonneg (sq_nonneg x) 2)
  have h₂ := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hn)) (sq_nonneg x)
  have h₃ := mul_nonneg (zero_le_one.trans hn) (sq_nonneg (x ^ 2 - 13 * k))
  linarith only [h₀, h₁, h₂, h₃]

theorem fourth_sum [Nonempty ι] (ha : ∀ i, a i ∈ Set.Icc 0 1) (hf : ∀ w i, |f w i| ≤ 1)
    (ht : ∀ w, ∑ i, f w i = -1)
    (e : ι → ι → W ≃ W)
    (he : ∀ i j w k, f (e i j w) k = f w (Equiv.swap i j k)) :
    ∑ w, block a f w ^ 4 ≤ ∑ _ : W, 169 * (∑ i, a i) ^ 2 := by
  let n : ℝ := Fintype.card ι
  let k := ∑ i, a i
  let X := block a f
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)
  have hk : 0 ≤ k := sum_nonneg fun i _ => (ha i).1
  have hkn : k ≤ n := by
    simpa [k, n] using sum_le_sum (s := univ) (fun i _ => (ha i).2)
  have h₁ (i : ι) :
      ∑ w, X w ^ 3 * (n * f w i + 1) ≤ ∑ w, n * (6 * X w ^ 2) := by
    have h := Finset.sum_le_sum (s := univ) (fun j _ => paired a f hf ha i j (e i j) (he i j))
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun (_ : ι) (w : W) =>
      6 * block a f w ^ 2)] at h
    simpa only [← mul_sum, sum_sub_distrib, ht, sum_const, card_univ, nsmul_eq_mul,
      sub_neg_eq_add, n, X, mul_left_comm (6 : ℝ)] using h
  have h₂ : ∑ w, X w ^ 3 * (n * X w + k) ≤ ∑ w, k * n * (6 * X w ^ 2) := by
    have h := Finset.sum_le_sum (s := univ)
      (fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (ha i).1)
    simp_rw [mul_sum] at h
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun i w =>
      a i * (n * (6 * X w ^ 2)))] at h
    have hx (w : W) : ∑ i, a i * (X w ^ 3 * (n * f w i + 1)) =
        X w ^ 3 * (n * X w + k) := by
      conv_rhs => rw [show n * X w = ∑ i, n * (a i * f w i) from mul_sum _ _ _]
      unfold k
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simpa only [hx, ← sum_mul, k, mul_assoc] using h
  have h₃ := Finset.sum_le_sum (s := univ) (fun w _ => fourth_gain (x := X w) hn hk hkn)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib] at h₃
  have h₄ : n * (∑ w, X w ^ 4 - ∑ _ : W, 169 * k ^ 2) ≤ 0 := by linarith only [h₂, h₃]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₄ (zero_lt_one.trans_le hn))

end Exchangeable
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
