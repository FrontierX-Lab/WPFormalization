import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselInverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassPositive

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

theorem K1_eq (j : ℕ) :
    cf j (K₁) = 3 * shiftedKernel j * (Real.pi ^ 2 / 2) ^ j := by
  rw [Bessel.K_coeff,shiftedKernel, rationalKernel,add_comm 1 j,oddFactorial_succ j,
    show oddFactorial 1 = 3 by decide]
  push_cast
  rw [← neg_one_mul (Real.pi ^ 2 / 2),mul_pow]
  have ho := Bessel.odd_pos j
  field_simp

theorem P0_eq (m : ℕ) :
    cf m (Bessel.P 0) = 3 * correctionKernel m * (Real.pi ^ 2 / 2) ^ m := by
  rw [Bessel.P,Bessel.cf_mul,correctionKernel,shiftedRow,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [K1_eq, Bessel.K_inv_theta,theta_rational]
  have he : (Real.pi ^ 2 / 2) ^ m =
      (Real.pi ^ 2 / 2) ^ j * (Real.pi ^ 2 / 2) ^ (m - j) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [he]
  ring

theorem correction (m : ℕ) :
    3 / 2 * correctionKernel (m + 1) * (Real.pi ^ 2 / 2) ^ (m + 1) =
      (C₀) * cf m Bessel.A := by
  have h : Bessel.P 0 = 1 + PowerSeries.X * (PowerSeries.C (Bessel.b 0) * Bessel.A) := by
    rw [Bessel.P,Bessel.A,← mul_assoc (PowerSeries.C _),← mul_assoc PowerSeries.X,
      ← Bessel.K_mul_inv 0,← add_mul,← eq_add_of_sub_eq (Bessel.K_rec 0).symm]
  have hc := congrArg (fun U : PowerSeries ℝ => cf (m + 1) U) h
  rw [P0_eq,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul] at hc
  simp only [PowerSeries.coeff_one, Nat.succ_ne_zero,ite_false] at hc
  norm_num [Bessel.b] at hc
  linarith only [hc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
