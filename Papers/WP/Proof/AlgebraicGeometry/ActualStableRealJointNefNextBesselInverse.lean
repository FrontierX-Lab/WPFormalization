import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselMoment

/-! Nonnegativity of all reciprocal series and the renewal equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem K_inv_deriv (r : ℕ) :
    derivative ((K r)⁻¹) = C (Real.pi ^ 2 / 2 / (2 * (r : ℝ) + 3)) *
      (P r * (K r)⁻¹) := by
  have he := congrArg derivative (K_inv_mul r)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, K_deriv, Derivation.map_one_eq_zero,
    neg_div, map_neg] at he
  have h := congrArg (· * (K r)⁻¹) he
  rw [add_mul, zero_mul, mul_comm (K r), mul_assoc _ (K r), K_mul_inv, mul_one] at h
  unfold P
  linear_combination h

theorem K_inv_zero (r : ℕ) : cf 0 ((K r)⁻¹) = 1 := by
  have he := congrArg constantCoeff (K_inv_mul r)
  rw [map_mul, K_constant, map_one, mul_one] at he
  exact (coeff_zero_eq_constantCoeff_apply _).trans he

theorem K_inv_nonneg (r n : ℕ) : 0 ≤ cf n ((K r)⁻¹) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [K_inv_zero]; exact zero_le_one
    | succ n =>
      apply nonneg_of_mul_nonneg_left _ (show 0 < (n : ℝ) + 1 by positivity)
      rw [← coeff_derivative, K_inv_deriv, coeff_C_mul, cf_mul]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      exact mul_nonneg (P_nonneg _ _) (ih _ (by omega))

theorem theta_eq : (K 0)⁻¹ = mk (theta 0) := by
  have he : mk (theta 0) * K 0 = 1 := by
    ext n
    rw [cf_mul, coeff_one]
    simp_rw [K_base, coeff_mk]
    exact theta_kernel_convolution 0 ⟨le_rfl, y₀_pos.le⟩ n
  calc
    _ = mk (theta 0) * K 0 * (K 0)⁻¹ := by rw [he, one_mul]
    _ = _ := by rw [mul_assoc, K_mul_inv, mul_one]

theorem K_inv_theta (n : ℕ) : cf n ((K 0)⁻¹) = theta 0 n := by
  rw [theta_eq, coeff_mk]

theorem A_D : A * (1 - D) = 1 := by
  rw [A, D, sub_sub_cancel, mul_assoc, ← mul_assoc (K 0)⁻¹, K_inv_mul, one_mul, K_mul_inv]

theorem A_rec : A = 1 + D * A := by
  have h := A_D
  rw [mul_sub, mul_one, mul_comm A D] at h
  exact (sub_eq_iff_eq_add.mp h)

theorem A_zero : cf 0 A = 1 := by
  rw [A, cf_mul]
  simp [K_zero, K_inv_zero]

theorem A_succ (n : ℕ) :
    cf (n + 1) A = ∑ j ∈ Finset.range (n + 1), d (j + 1) * cf (n - j) A := by
  conv => lhs; rw [A_rec]
  rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add, cf_mul,
    Finset.sum_range_succ']
  have hd : cf 0 D = 0 := d_zero
  simp only [d, hd, zero_mul, add_zero, Nat.add_sub_add_right]

theorem A_nonneg (n : ℕ) : 0 ≤ cf n A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [A_zero]; exact zero_le_one
    | succ n =>
      rw [A_succ]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (d_nonneg _) (ih _ (by omega))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
