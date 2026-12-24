import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselError

/-! Normalized residual of the first-order row equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def deltaSeries (g : ℕ) (U : PowerSeries ℝ) :=
  C (10 / Real.pi ^ 2) * (K 1 * (K 2)⁻¹ * derivative U) -
    C (2 * (g : ℝ) - 1) * U

def B : ℝ := Real.pi ^ 2 / 10

theorem B_pos : 0 < B := by unfold B; positivity

theorem P_cancel : P 1 * (K 1 * (K 2)⁻¹) = 1 := by
  rw [← mul_assoc, P_mul, K_mul_inv]

theorem B_cancel : C B * C (10 / Real.pi ^ 2) = (1 : PowerSeries ℝ) := by
  rw [← map_mul, B, show Real.pi ^ 2 / 10 * (10 / Real.pi ^ 2) = 1 by
    field_simp, map_one]

theorem U_equation (g : ℕ) (U : PowerSeries ℝ) :
    derivative U = C B * P 1 * (C (2 * (g : ℝ) - 1) * U + deltaSeries g U) := by
  rw [deltaSeries, add_sub_cancel, ← mul_assoc, mul_right_comm (C B), B_cancel, one_mul,
    ← mul_assoc, P_cancel, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
