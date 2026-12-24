import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselRowUpper

/-! The first and second shifted kernels give a pair of projected row inequalities. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

theorem V_derivative (g : ℕ) (U : PowerSeries ℝ) :
    derivative (K 1 * U) =
      C B * (C (2 * (g : ℝ) - 2) * (K 2 * U) + K 2 * deltaSeries g U) := by
  have hd : derivative (K 1) = -C B * K 2 := by
    rw [K_deriv, show -(Real.pi ^ 2 / 2) / (2 * ((1 : ℕ) : ℝ) + 3) = -B by
      unfold B; push_cast; ring, map_neg]
  have hk : K 1 * P 1 = K 2 := by rw [mul_comm, P_mul]
  have ha : C (2 * (g : ℝ) - 2) = (C (2 * (g : ℝ) - 1) - 1 : PowerSeries ℝ) := by
    rw [show 2 * (g : ℝ) - 2 = 2 * (g : ℝ) - 1 - 1 by ring, map_sub, map_one]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, U_equation g U, ← mul_assoc (K 1),
    mul_left_comm (K 1), hk, ha]
  ring

theorem V_coeff (g n : ℕ) (U : PowerSeries ℝ) :
    cf n (derivative (K 1 * U)) =
      B * ((2 * (g : ℝ) - 2) * cf n (K 2 * U) + cf n (K 2 * deltaSeries g U)) := by
  rw [V_derivative g, coeff_C_mul, map_add, coeff_C_mul]

theorem V_mul (U : PowerSeries ℝ) : P 1 * (K 1 * U) = K 2 * U := by
  rw [← mul_assoc, P_mul]

theorem V_zero (r : ℕ) (U : PowerSeries ℝ) : cf 0 (K r * U) = cf 0 U := by
  rw [cf_mul]
  simp [K_zero]

theorem W_coeff (n : ℕ) (U : PowerSeries ℝ) :
    cf (n + 1) (K 0 * U) =
      cf (n + 1) (K 1 * U) - 2 / 3 * B * cf n (K 2 * U) := by
  have hb : b 0 = 2 / 3 * B := by unfold b B; push_cast; ring
  rw [K_rec 0, sub_mul, mul_assoc, mul_assoc, map_sub, coeff_succ_X_mul, coeff_C_mul, hb]

variable {g n : ℕ} {U : PowerSeries ℝ}

theorem V_step (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ j ≤ n, cf j U ≤ cf n U)
    (he : ∀ j ≤ n, -(1 / 15) * cf j U ≤ cf j (deltaSeries g U) ∧
      cf j (deltaSeries g U) ≤ 0.16 * cf j U) :
    B * (2 * (g : ℝ) - 2.45) * cf n (P 1 * (K 1 * U)) ≤ cf n (derivative (K 1 * U)) ∧
    cf n (derivative (K 1 * U)) ≤ B * (2 * (g : ℝ) - 1.45) * cf n (P 1 * (K 1 * U)) := by
  rw [V_coeff g, V_mul, mul_assoc B, mul_assoc B (2 * (g : ℝ) - 1.45)]
  obtain ⟨hl,hh⟩ := eta_bounds hw hu he
  constructor <;> apply mul_le_mul_of_nonneg_left _ B_pos.le <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
