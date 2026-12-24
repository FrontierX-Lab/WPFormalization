import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselTail

/-! Finite renewal bounds without passage to a formal infinite product. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem tail_nonneg (n : ℕ) : 0 ≤ tail n := by
  by_contra! hn
  obtain ⟨m,hm⟩ := exists_nat_gt (2.04 * n / (-(tail n) * 0.29))
  rw [div_lt_iff₀ (mul_pos (neg_pos.mpr hn) (by norm_num))] at hm
  let f (j : ℕ) := tail j * cf (n + m - j) A
  have hlo : (∑ j ∈ Finset.range n, f j) ≤ ∑ _j ∈ Finset.range n, (2.04 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    exact (mul_le_of_le_one_left (A_nonneg _) (tail_le j)).trans (prelim _).2
  have hhi : (∑ j ∈ Finset.range (m + 1), f (n + j)) ≤
      ∑ _j ∈ Finset.range (m + 1), tail n * 0.29 := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_right (tail_mono (Nat.le_add_right n j))
      (A_nonneg _)).trans (mul_le_mul_of_nonpos_left (prelim _).1 hn.le)
  have ht : (∑ j ∈ Finset.range (n + (m + 1)), f j) = 1 := tail_conv (n + m)
  rw [Finset.sum_range_add] at ht
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hlo hhi
  linarith

theorem A_upper (n : ℕ) : cf n A ≤ 1 := by
  rw [← tail_conv n, Finset.sum_range_succ', tail_zero, Nat.sub_zero, one_mul]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (tail_nonneg _) (A_nonneg _))

theorem tail_uniform (n : ℕ) : ((n : ℝ) + 1) * tail n * 0.29 ≤ 1 := by
  have h : (∑ _j ∈ Finset.range (n + 1), tail n * 0.29) ≤
      ∑ j ∈ Finset.range (n + 1), tail j * cf (n - j) A := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul (tail_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (prelim _).1 (by norm_num) (tail_nonneg _)
  rw [tail_conv, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
