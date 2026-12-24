import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShellMonotone

/-! Weighted transport between adjacent two-point diagonals. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem shell_raise_sum (X : ℕ → ℕ → ℝ) (t : ℕ) :
    (∑ u ∈ Finset.range (t + 1),
      (((u : ℝ) + 1) * X (u + 1) (t - u) +
        (((t - u : ℕ) : ℝ) + 1) * X u (t - u + 1))) =
    ((t : ℝ) + 1) * (∑ u ∈ Finset.range (t + 1 + 1), X u (t + 1 - u)) := by
  let A := fun u : ℕ => (u : ℝ) * X u (t + 1 - u)
  let B := fun u : ℕ => ((t : ℝ) + 1 - u) * X u (t + 1 - u)
  have he : ((t : ℝ) + 1) * (∑ u ∈ Finset.range (t + 1 + 1), X u (t + 1 - u)) =
      ∑ u ∈ Finset.range (t + 1 + 1), (A u + B u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold A B
    ring
  have ha : A 0 = 0 := by simp [A]
  have hb : B (t + 1) = 0 := by simp [B]
  rw [he, Finset.sum_add_distrib (f := A), Finset.sum_range_succ' A, Finset.sum_range_succ B,
    ha, hb, add_zero, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  unfold A B
  rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right,
    show t + 1 - u = t - u + 1 by omega]
  ring

theorem raw_average (P : PsiTheory) {g i t : ℕ} (hg : 2 ≤ g)
    (hd : t + 3 + i = 3 * g - 2) :
    ((t : ℝ) + 1) * rawChild P g i ≤ ((t : ℝ) + 2) * rawChild P g (i + 1) := by
  let X := markedPair P g
  have h (u) (hu : u ∈ Finset.range (t + 1)) :
      ((u : ℝ) + 1) * X (u + 1) (t - u) + (((t - u : ℕ) : ℝ) + 1) * X u (t - u + 1) ≤
        ((t : ℝ) + 2) * X u (t - u) := by
    have he : ((t : ℝ) + 2) = ((u : ℝ) + 1) + (((t - u : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hu))]
      ring
    rw [he, add_mul ((u : ℝ) + 1) _ (X u (t - u))]
    obtain ⟨hl,hr⟩ := pair_raise P hg u (t - u)
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
      (mul_le_mul_of_nonneg_left hr (by positivity))
  have hh := Finset.sum_le_sum h
  unfold X at hh
  rw [shell_raise_sum, ← Finset.mul_sum, ← rawChild_shell P hg (t := t + 1) (m := i) (by omega),
    ← rawChild_shell P hg (t := t) (m := i + 1) (by omega)] at hh
  linear_combination hh / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
