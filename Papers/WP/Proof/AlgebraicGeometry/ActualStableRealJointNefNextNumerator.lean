import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCommutator

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem inverse_weighted (U : ℕ → ℝ) (b : ℝ) (m : ℕ) :
    inverseRow (fun n => ratioWeight b n * U (n + 1)) m =
    ∑ j ∈ Finset.range (m + 1 + 1), (rationalKernel j : ℝ) *
      ((((m : ℝ) + 1 - j) * (b - 2 * ((m : ℝ) - j))) * U (m + 1 - j)) := by
  rw [Finset.sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
  unfold inverseRow
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  dsimp only [ratioWeight]
  rw [Nat.cast_sub h, show m - j + 1 = m + 1 - j by omega]
  ring

theorem inverse_weighted_difference (U : ℕ → ℝ) (b : ℝ) (m : ℕ) :
    inverseRow (fun n => ratioWeight b n * U (n + 1)) m -
      ratioWeight b m * inverseRow U (m + 1) =
      inverseRow U m + (b - 4 * m - 3) * shiftedRow U m := by
  rw [inverse_weighted]
  unfold inverseRow shiftedRow
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ',
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Nat.cast_zero, sub_zero, show ratioWeight b m =
    ((m : ℝ) + 1) * (b - 2 * m) from rfl, mul_left_comm (rationalKernel 0 : ℝ),
    sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
  have h := kernel_difference b m j
  unfold ratioWeight at h
  linear_combination U (m - j) * h

theorem numerator_formula (d : ℕ) (W : ℕ → ℝ) (m : ℕ) :
    orderNumerator d W m =
      ratioWeight (2 * (d : ℝ) + 1) m * W (m + 1) + W m +
        (2 * (d : ℝ) - 2 - 4 * m) * shiftedRow (forwardRow W) m := by
  have h := inverse_weighted_difference (forwardRow W) (2 * (d : ℝ) + 1) m
  rw [inverse_forward, inverse_forward] at h
  unfold orderNumerator
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
