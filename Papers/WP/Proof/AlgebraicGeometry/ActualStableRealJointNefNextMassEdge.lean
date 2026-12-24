import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassShell

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem edge_shift (X : ℕ → ℕ → ℝ) (t : ℕ) :
    (∑ u ∈ Finset.range (t + 1),
      ((2 * (u : ℝ) + 1) * X (u + 1) (t - u) +
      (2 * ((t - u : ℕ) : ℝ) + 1) * X u (t - u + 1))) =
    2 * (t : ℝ) * (∑ u ∈ Finset.range (t + 1 + 1), X u (t + 1 - u)) +
      X 0 (t + 1) + X (t + 1) 0 := by
  let A := fun u : ℕ => (2 * (u : ℝ) - 1) * X u (t + 1 - u)
  let B := fun u : ℕ => (2 * ((t : ℝ) - u) + 1) * X u (t + 1 - u)
  have he : 2 * (t : ℝ) * (∑ u ∈ Finset.range (t + 1 + 1), X u (t + 1 - u)) =
      ∑ u ∈ Finset.range (t + 1 + 1), (A u + B u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold A B
    ring
  conv_rhs => rw [he, Finset.sum_add_distrib, Finset.sum_range_succ' A, Finset.sum_range_succ B]
  have ha : A 0 = -X 0 (t + 1) := by simp [A]
  have hb : B (t + 1) = -X (t + 1) 0 := by simp [B]; ring
  rw [ha, hb]
  have hh : (∑ u ∈ Finset.range (t + 1),
      ((2 * (u : ℝ) + 1) * X (u + 1) (t - u) +
      (2 * ((t - u : ℕ) : ℝ) + 1) * X u (t - u + 1))) =
      ∑ u ∈ Finset.range (t + 1), (A (u + 1) + B u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    unfold A B
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right,
      show t + 1 - u = t - u + 1 by omega]
    ring
  rw [hh, Finset.sum_add_distrib]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
