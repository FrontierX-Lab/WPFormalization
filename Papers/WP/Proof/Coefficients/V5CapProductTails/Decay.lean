import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CapProductTails
open Filter Finset
open scoped BigOperators

def powerTail (β : ℝ) (j : ℕ) : ℝ := ((j : ℝ)+1)^β

def tailMass (β : ℝ) : ℝ := ∑' j : ℕ, powerTail β j

lemma powerTail_pos (β : ℝ) (j : ℕ) : 0 < powerTail β j :=
  Real.rpow_pos_of_pos (by positivity) _

lemma powerTail_summable (β : ℝ) (hβ : β < -1) : Summable (powerTail β) := by
  change Summable (fun j : ℕ => ((j : ℝ)+1)^β)
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hβ)

lemma tailMass_pos (β : ℝ) (hβ : β < -1) : 0 < tailMass β :=
  (powerTail_pos β 0).trans_le
    ((powerTail_summable β hβ).le_tsum 0 (fun j _ => (powerTail_pos β j).le))

lemma large_index_decay (β : ℝ) (hβ : β ≤ 0) (n k : ℕ)
    (hk : ((n : ℝ)+1)/2 ≤ (k : ℝ)+1) :
    powerTail β k ≤ (2 : ℝ)^(-β) * powerTail β n := by
  have hp : 0 < ((n : ℝ)+1)/2 := by positivity
  have h := Real.rpow_le_rpow_of_nonpos hp hk hβ
  calc
    _ ≤ (((n : ℝ)+1)/2)^β := h
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [powerTail]
      ring

/-- A summable power tail is closed under finite coefficient convolution.
No result about an actual geometric sequence is supplied as a premise here. -/
lemma convolution_decay (β : ℝ) (hβ : β < -1)
    (a b : ℕ → ℝ) (Ca Cb : ℝ) (hCa : 0 < Ca) (hCb : 0 < Cb)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ Ca * powerTail β j)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ Cb * powerTail β j) (n : ℕ) :
    (∑ k ∈ range (n+1), a k * b (n-k)) ≤
      (2 * (2 : ℝ)^(-β) * tailMass β * Ca * Cb) * powerTail β n := by
  let D : ℝ := (2 : ℝ)^(-β) * powerTail β n
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (powerTail_pos β n)
  have ht (k : ℕ) (hk : k ∈ range (n+1)) :
      a k * b (n-k) ≤ D * (Ca * b (n-k) + Cb * a k) := by
    have hkn : k ≤ n := by
      have hlt := mem_range.mp hk
      omega
    by_cases hl : ((n : ℝ)+1)/2 ≤ (k : ℝ)+1
    · have hu := (ha k).2.trans (mul_le_mul_of_nonneg_left (large_index_decay β (by linarith) n k hl) hCa.le)
      have hh := mul_le_mul_of_nonneg_right hu (hb (n-k)).1
      dsimp only [D] at hh ⊢
      nlinarith only [hh,mul_nonneg hD.le (mul_nonneg hCb.le (ha k).1)]
    · have hr : ((n : ℝ)+1)/2 ≤ ((n-k : ℕ) : ℝ)+1 := by
        rw [Nat.cast_sub hkn]
        linarith
      have hu := (hb (n-k)).2.trans (mul_le_mul_of_nonneg_left (large_index_decay β (by linarith) n (n-k) hr) hCb.le)
      have hh := mul_le_mul_of_nonneg_left hu (ha k).1
      dsimp only [D] at hh ⊢
      nlinarith only [hh,mul_nonneg hD.le (mul_nonneg hCa.le (hb (n-k)).1)]
  have hsumTail : (∑ k ∈ range (n+1), powerTail β k) ≤ tailMass β :=
    (powerTail_summable β hβ).sum_le_tsum _ (fun k _ => (powerTail_pos β k).le)
  have hsumA : (∑ k ∈ range (n+1), a k) ≤ Ca * tailMass β := by
    calc
      _ ≤ ∑ k ∈ range (n+1), Ca * powerTail β k := sum_le_sum (fun k _ => (ha k).2)
      _ = Ca * ∑ k ∈ range (n+1), powerTail β k := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumTail hCa.le
  have hsumB : (∑ k ∈ range (n+1), b (n-k)) ≤ Cb * tailMass β := by
    have he : (∑ k ∈ range (n+1), b (n-k)) = ∑ k ∈ range (n+1), b k := by
      simpa only [Nat.add_sub_cancel] using sum_range_reflect b (n+1)
    rw [he]
    calc
      _ ≤ ∑ k ∈ range (n+1), Cb * powerTail β k := sum_le_sum (fun k _ => (hb k).2)
      _ = Cb * ∑ k ∈ range (n+1), powerTail β k := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumTail hCb.le
  calc
    _ ≤ ∑ k ∈ range (n+1), D * (Ca * b (n-k) + Cb * a k) := sum_le_sum ht
    _ = D * (Ca * (∑ k ∈ range (n+1), b (n-k)) + Cb * (∑ k ∈ range (n+1), a k)) := by
      simp only [mul_add,mul_sum,sum_add_distrib]
    _ ≤ D * (Ca * (Cb * tailMass β) + Cb * (Ca * tailMass β)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hsumB hCa.le)
        (mul_le_mul_of_nonneg_left hsumA hCb.le)) hD.le
    _ = _ := by dsimp only [D];ring

end WP.V5.Stage1.CapProductTails
