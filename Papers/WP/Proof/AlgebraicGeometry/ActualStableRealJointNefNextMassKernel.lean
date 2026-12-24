import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassRow

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem insertion_kernel (W : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (-(j : ℝ) * shiftedKernel j) *
      forwardRow W (m - j)) =
      (3 * shiftedRow (forwardRow W) m - W m) / 2 := by
  have h : W m = inverseRow (forwardRow W) m := (inverse_forward W m).symm
  rw [h, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), shiftedRow, inverseRow, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : (2 * (j : ℝ) + 3) * shiftedKernel j = (rationalKernel j : ℝ) := by
    exact mul_div_cancel₀ _ (by positivity)
  linear_combination -forwardRow W (m - j) * he

theorem insertion_expansion (W : ℕ → ℝ) (m : ℕ) :
    (3 * shiftedRow (forwardRow W) m - W m) / 2 =
      ∑ i ∈ Finset.range m, (3 / 2 * correctionKernel (i + 1)) * W (m - (i + 1)) := by
  have h : rationalTheta 0 = 1 := by
    simpa [rationalKernel_zero] using rational_convolution 0
  have hc : correctionKernel 0 = 1 / 3 := by
    norm_num [correctionKernel, shiftedRow, shiftedKernel, h, rationalKernel_zero]
  rw [correction_expansion, Finset.sum_range_succ', hc, Nat.sub_zero]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
