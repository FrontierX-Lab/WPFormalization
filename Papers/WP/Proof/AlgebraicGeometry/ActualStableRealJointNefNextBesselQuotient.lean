import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselBasic

/-! Continued fractions and nonnegative convolution coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem K_rec (r : ℕ) :
    K r = K (r + 1) - PowerSeries.X * (C (b r) * K (r + 2)) := by
  ext j
  cases j with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, K_constant]
  | succ j =>
    rw [map_sub, coeff_succ_X_mul, coeff_C_mul]
    exact K_adjacent r j

theorem K_deriv (r : ℕ) :
    derivative (K r) = C (-(Real.pi ^ 2 / 2) / (2 * (r : ℝ) + 3)) * K (r + 1) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, mul_comm]
  exact K_differential r n

theorem P_rec (r : ℕ) :
    P r = 1 + PowerSeries.X * (C (b r) * (P r * P (r + 1))) := by
  apply mul_right_cancel₀ (show K r ≠ 0 by
    intro he
    simpa [he] using K_constant r)
  rw [P_mul, add_mul, one_mul, mul_assoc, mul_assoc, mul_right_comm (P r), P_mul,
    mul_comm (K (r + 1)), P_mul]
  conv => rhs; lhs; rw [K_rec]
  exact (sub_add_cancel _ _).symm

theorem P_succ (r n : ℕ) :
    cf (n + 1) (P r) = b r * cf n (P r * P (r + 1)) := by
  conv => lhs; rw [P_rec r]
  rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add,
    coeff_succ_X_mul, coeff_C_mul]

theorem cf_mul (U V : PowerSeries ℝ) (n : ℕ) :
    cf n (U * V) = ∑ j ∈ Finset.range (n + 1), cf j U * cf (n - j) V := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem P_nonneg (r j : ℕ) : 0 ≤ cf j (P r) := by
  induction j using Nat.strong_induction_on generalizing r with
  | h j ih =>
    cases j with
    | zero => rw [P_zero]; exact zero_le_one
    | succ j =>
      rw [P_succ, cf_mul]
      refine mul_nonneg (b_pos r).le (Finset.sum_nonneg fun i hi => ?_)
      exact mul_nonneg (ih i (Finset.mem_range.mp hi) _) (ih (j - i) (by omega) _)

theorem D_eq :
    D = PowerSeries.X * (C (b 0) + C (b 1) * P 2) := by
  unfold D
  rw [K_rec, K_rec 1]
  change 1 - (K 2 - PowerSeries.X * (C (b 1) * K 3) -
    PowerSeries.X * (C (b 0) * K 2)) * (K 2)⁻¹ = _
  rw [sub_mul, sub_mul, K_mul_inv, mul_assoc, mul_assoc, mul_assoc PowerSeries.X,
    mul_assoc (C (b 0)), K_mul_inv, mul_one]
  change 1 - (1 - PowerSeries.X * (C (b 1) * P 2) - PowerSeries.X * C (b 0)) = _
  ring

theorem d_zero : d 0 = 0 := by
  simp [d, D_eq, coeff_zero_eq_constantCoeff_apply]

theorem d_succ (j : ℕ) : d (j + 1) = (if j = 0 then b 0 else 0) + b 1 * cf j (P 2) := by
  rw [d, D_eq, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C]

theorem d_nonneg (j : ℕ) : 0 ≤ d j := by
  cases j with
  | zero => rw [d_zero]
  | succ j =>
    rw [d_succ]
    exact add_nonneg (by split <;> first | exact (b_pos _).le | exact le_rfl)
      (mul_nonneg (b_pos _).le (P_nonneg _ _))

theorem d_one : d 1 = b 0 + b 1 := by
  rw [d_succ 0, ite_eq_left rfl, P_zero, mul_one]

theorem d_one_lower : 1.34 * (Real.pi ^ 2 / 15) ≤ d 1 := by
  rw [d_one]
  norm_num [b]
  linarith [sq_nonneg Real.pi]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
