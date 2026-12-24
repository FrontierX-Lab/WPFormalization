import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextNumerator

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis

def correctionKernel := shiftedRow (fun j => (rationalTheta j : ℝ))

theorem shifted_scale (j : ℕ) :
    shiftedKernel j * (Real.pi ^ 2 / 2) ^ j = (-1 : ℝ) ^ j * absoluteDilaton j := by
  unfold shiftedKernel rationalKernel absoluteDilaton
  rw [oddFactorial_succ]
  push_cast
  have ho : 0 < (oddFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  field_simp

theorem correction_nonneg (m : ℕ) : 0 ≤ correctionKernel m := by
  let f := fun j => absoluteDilaton j * theta 0 (m - j)
  have hc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hf (j) : 0 ≤ f j :=
    mul_nonneg (absoluteDilaton_antitone _).1 (by linarith [piTheta_ge_one 0 hc (m - j)])
  have hθ := theta_monotone_of_weight_nonneg 0 (weight_nonneg 0 hc)
  have hm (j) : f (j + 1) ≤ f j :=
    mul_le_mul (absoluteDilaton_antitone _).2 (hθ (by omega))
      (by linarith [piTheta_ge_one 0 hc (m - (j + 1))]) (absoluteDilaton_antitone _).1
  have h := (alternating_range f hf hm (m + 1) 0).1
  apply nonneg_of_mul_nonneg_right _ (show 0 < (Real.pi ^ 2 / 2) ^ m by positivity)
  unfold correctionKernel shiftedRow
  rw [Finset.mul_sum]
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (Real.pi ^ 2 / 2) ^ m =
      (Real.pi ^ 2 / 2) ^ j * (Real.pi ^ 2 / 2) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  dsimp only [f]
  rw [zero_add, theta_rational, ← mul_assoc, ← shifted_scale, he]
  ring

theorem correction_expansion (W : ℕ → ℝ) (m : ℕ) :
    shiftedRow (forwardRow W) m =
      ∑ j ∈ Finset.range (m + 1), correctionKernel j * W (m - j) := by
  let K := PowerSeries.mk shiftedKernel
  let T := PowerSeries.mk (fun j => (rationalTheta j : ℝ))
  have ht : PowerSeries.mk (forwardRow W) = T * PowerSeries.mk W := by
    ext n
    rw [mul_comm T, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [T, PowerSeries.coeff_mk, forwardRow, mul_comm]
  have hk : PowerSeries.mk correctionKernel = K * T := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [K, T, PowerSeries.coeff_mk, correctionKernel, shiftedRow]
  have he : K * PowerSeries.mk (forwardRow W) =
      PowerSeries.mk correctionKernel * PowerSeries.mk W := by
    rw [ht, hk, mul_assoc]
  have h := congrArg (PowerSeries.coeff m) he
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, K,
    PowerSeries.coeff_mk] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
