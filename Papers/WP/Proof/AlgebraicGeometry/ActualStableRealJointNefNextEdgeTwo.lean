import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPairTwo

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem edge_shift_two (X : ℕ → ℕ → ℝ) (t : ℕ) :
    (∑ u ∈ Finset.range (t + 1),
      ((2 * (u : ℝ) + 1) * X (u + 2) (t - u) +
      (2 * ((t - u : ℕ) : ℝ) + 1) * X u (t - u + 2))) =
    2 * ((t : ℝ) - 1) * (∑ u ∈ Finset.range (t + 1 + 1 + 1), X u (t + 2 - u)) +
      3 * X 0 (t + 2) + X 1 (t + 1) + X (t + 1) 1 + 3 * X (t + 2) 0 := by
  let A := fun u : ℕ => (2 * (u : ℝ) - 3) * X u (t + 2 - u)
  let B := fun u : ℕ => (2 * ((t : ℝ) - u) + 1) * X u (t + 2 - u)
  have he : 2 * ((t : ℝ) - 1) * (∑ u ∈ Finset.range (t + 1 + 1 + 1), X u (t + 2 - u)) =
      ∑ u ∈ Finset.range (t + 1 + 1 + 1), (A u + B u) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold A B
    ring
  conv_rhs =>
    rw [he, Finset.sum_add_distrib, Finset.sum_range_succ' A, Finset.sum_range_succ B,
      Finset.sum_range_succ' (fun u => A (u + 1)), Finset.sum_range_succ B]
  have ha : A 0 = -3 * X 0 (t + 2) := by simp [A]
  have hc : A 1 = -X 1 (t + 1) := by simp [A]; ring
  have hb : B (t + 1 + 1) = -3 * X (t + 2) 0 := by
    change B (t + 2) = _
    simp [B]
    ring
  have hd : B (t + 1) = -X (t + 1) 1 := by simp [B]; ring
  rw [ha, hc, hb, hd]
  have hh : (∑ u ∈ Finset.range (t + 1),
      ((2 * (u : ℝ) + 1) * X (u + 2) (t - u) +
      (2 * ((t - u : ℕ) : ℝ) + 1) * X u (t - u + 2))) =
      ∑ u ∈ Finset.range (t + 1), (A (u + 2) + B u) := by
    apply Finset.sum_congr rfl
    intro u hu
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    unfold A B
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_add_right,
      show t + 2 - u = t - u + 2 by omega]
    ring
  rw [hh, Finset.sum_add_distrib]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
