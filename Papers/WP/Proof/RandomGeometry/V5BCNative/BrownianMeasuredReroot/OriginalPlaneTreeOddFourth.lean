import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalExchangeableFourthMoment
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddBridgeExchange

/-! Uniform fourth moments for integer increments of the odd simple bridge. -/

noncomputable section
set_option autoImplicit false
open Finset

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

variable {m : ℕ}

theorem fourth_weighted (a : Fin (2 * m + 1) → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 1) :
    ∑ w : OddBridge m, (uniform m w).toReal * (∑ i, a i * w.sign i) ^ 4 ≤
      169 * (∑ i, a i) ^ 2 := by
  let f (w : OddBridge m) i := (w.sign i : ℝ)
  have hf (w : OddBridge m) (i) : |f w i| ≤ 1 := by
    unfold f
    exact_mod_cast (w.sign_abs i).le
  have ht (w : OddBridge m) : ∑ i, f w i = -1 := by
    unfold f
    exact_mod_cast w.sign_sum
  have h := Exchangeable.fourth_sum a f ha hf ht transpose
    (fun i j w k => by simp only [f, sign_transpose])
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  simp only [uniform, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← mul_sum]
  have hpos : 0 < (Fintype.card (OddBridge m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  exact (inv_mul_le_iff₀ hpos).mpr h

private theorem prefix_ones (n k : ℕ) (hk : k ≤ n) :
    ∑ i : Fin n, (if i.val < k then (1 : ℝ) else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < k then (1 : ℝ) else 0)]
  rw [← sum_filter]
  have he : (range n).filter (fun i => i < k) = range k := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [he, sum_const, card_range, nsmul_eq_mul, mul_one]

theorem fourth_height_increment :
    ∃ C : ℝ, 0 < C ∧ ∀ (m i j : ℕ), i ≤ j → j ≤ 2 * m + 1 →
      (∑ w : OddBridge m, (uniform m w).toReal * ((w.height j - w.height i : ℤ) : ℝ) ^ 4) ≤
        C * ((j - i : ℕ) : ℝ) ^ 2 := by
  refine ⟨169, by norm_num, ?_⟩
  intro m i j hij hj
  let a (r : Fin (2 * m + 1)) :=
    (if r.val < j then (1 : ℝ) else 0) - (if r.val < i then (1 : ℝ) else 0)
  have ha (r) : a r ∈ Set.Icc 0 1 := by
    unfold a
    split_ifs <;> norm_num [Set.mem_Icc]
    omega
  have he (w : OddBridge m) :
      (∑ r, a r * w.sign r) = ((w.height j - w.height i : ℤ) : ℝ) := by
    rw [← w.sign_height j hj, ← w.sign_height i (hij.trans hj)]
    simp only [a, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, Int.cast_sub,
      Int.cast_sum, Int.cast_ite, Int.cast_zero]
  have hs : (∑ r, a r) = ((j - i : ℕ) : ℝ) := by
    unfold a
    rw [sum_sub_distrib, prefix_ones _ _ hj, prefix_ones _ _ (hij.trans hj), Nat.cast_sub hij]
  simpa only [he, hs] using fourth_weighted a ha

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
