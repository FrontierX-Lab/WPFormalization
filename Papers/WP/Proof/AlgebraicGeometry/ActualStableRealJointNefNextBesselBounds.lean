import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselRenewal

/-! The renewal coefficients lie between 0.91 and 1 in every finite degree. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem tail_step (n : ℕ) : tail (n + 1) = tail n - d (n + 1) := by
  simp only [tail, psum, d, Finset.sum_range_succ]
  ring

theorem tail_eq (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), tail j) =
      (∑ j ∈ Finset.range (n + 1), (j : ℝ) * d j) + ((n : ℝ) + 1) * tail n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1),
      ih, tail_step, Nat.cast_add, Nat.cast_one]
    ring

theorem tail_le_moment {n m : ℕ} (hm : n ≤ m) :
    (∑ j ∈ Finset.range (n + 1), tail j) ≤
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * d j) + ((n : ℝ) + 1) * tail m := by
  induction m, hm using Nat.le_induction with
  | base => exact (tail_eq n).le
  | succ m hm ih =>
    rw [Finset.sum_range_succ _ (m + 1), tail_step, Nat.cast_add, Nat.cast_one]
    have h : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right h (d_nonneg (m + 1))]

theorem tail_sum (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), tail j) ≤ 1.09 := by
  by_contra! hn
  let e := (∑ j ∈ Finset.range (n + 1), tail j) - 1.09
  have he : 0 < e := sub_pos.mpr hn
  obtain ⟨j,hj⟩ := exists_nat_gt (((n : ℝ) + 1) / (e * 0.29))
  rw [div_lt_iff₀ (by positivity)] at hj
  let m := n + j
  have hu : e ≤ ((n : ℝ) + 1) * tail m := by
    unfold e
    linarith [tail_le_moment (n := n) (m := m) (Nat.le_add_right _ _), d_sum_bound m]
  have h₁ : (j : ℝ) * (e * 0.29) ≤ ((m : ℝ) + 1) * (e * 0.29) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ ((m : ℝ) + 1) * 0.29 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (tail_uniform m)
    (show 0 ≤ (n : ℝ) + 1 by positivity)
  linarith

theorem A_lower (n : ℕ) : 0.91 ≤ cf n A := by
  have h := tail_conv n
  have hu := tail_sum n
  rw [Finset.sum_range_succ', tail_zero, Nat.sub_zero, one_mul] at h
  rw [Finset.sum_range_succ', tail_zero] at hu
  have h₁ : (∑ j ∈ Finset.range n, tail (j + 1) * cf (n - (j + 1)) A) ≤
      ∑ j ∈ Finset.range n, tail (j + 1) :=
    Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (tail_nonneg _) (A_upper _)
  linarith

theorem A_bounds (n : ℕ) : 0.91 ≤ cf n A ∧ cf n A ≤ 1 := ⟨A_lower n, A_upper n⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
