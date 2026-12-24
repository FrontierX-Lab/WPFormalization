import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselProjectedScale

/-! The leading two moments for small genus require only coarse residual estimates. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem T_one : T (5 / 9) 1 = Real.pi ^ 2 / 18 := by
  rw [T_step _ 0]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, T_zero, Nat.sub_zero, P_zero,
    Nat.cast_zero]
  unfold B
  ring

theorem K_two_one : cf 1 (K 2) = -(Real.pi ^ 2 / 14) := by
  rw [K_sign, show (1 : ℕ) = 0 + 1 by rfl, u_step 0, u_zero]
  norm_num

theorem K_first (U : PowerSeries ℝ) :
    cf 1 (K 2 * U) = cf 1 U - Real.pi ^ 2 / 14 * cf 0 U := by
  rw [cf_mul]
  norm_num [Finset.sum_range_succ, K_zero, K_two_one]
  ring

theorem U_grows_two {U : PowerSeries ℝ} (hu : 0 ≤ cf 0 U)
    (he : -(1 / 15) * cf 0 U ≤ cf 0 (deltaSeries 2 U)) :
    2 * cf 0 U ≤ cf 1 U := by
  have h := congrArg (cf 0) (U_equation 2 U)
  rw [coeff_derivative, mul_assoc, coeff_C_mul, cf_mul] at h
  simp only [Nat.cast_zero, zero_add, mul_one, Finset.range_one,
    Finset.sum_singleton, P_zero, Nat.sub_zero, one_mul, map_add, coeff_C_mul] at h
  have hb : 0.9 ≤ B := by unfold B; nlinarith [Real.pi_gt_three]
  have ha : (2 : ℝ) * cf 0 U ≤ B * ((2 * ((2 : ℕ) : ℝ) - 1) * cf 0 U +
      cf 0 (deltaSeries 2 U)) := by
    have hc : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_right hb
      (show 0 ≤ 3 * cf 0 U + cf 0 (deltaSeries 2 U) by linarith)]
  exact ha.trans_eq h.symm

theorem eta_one_upper {U E : PowerSeries ℝ}
    (hu : 0 ≤ cf 0 U) (hu' : 2 * cf 0 U ≤ cf 1 U)
    (h₀ : -(1 / 15) * cf 0 U ≤ cf 0 E) (h₁ : cf 1 E ≤ 0.23 * cf 1 U) :
    cf 1 (K 2 * E) ≤ 0.55 * cf 1 (K 2 * U) := by
  rw [K_first, K_first]
  have hp : 0 ≤ Real.pi ^ 2 / 14 := by positivity
  have hq : Real.pi ^ 2 / 14 ≤ 0.705 := by linarith [pi_sq]
  linarith [mul_le_mul_of_nonneg_left h₀ hp, mul_le_mul_of_nonneg_right hq hu]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
