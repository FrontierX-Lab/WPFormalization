import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselDelta

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

open PowerSeries

theorem K_line : (K₁) * (K₂)⁻¹ =
    (1 - Bessel.D) + PowerSeries.X * C (Bessel.b 0) := by
  rw [Bessel.D,sub_sub_cancel,Bessel.K_rec 0,sub_mul,mul_assoc PowerSeries.X,mul_assoc (C _),
    Bessel.K_mul_inv,mul_one,sub_add_cancel]

theorem derivative_row (P : PsiTheory) (g : ℕ) :
    derivative (PowerSeries.mk (row P g)) = PowerSeries.mk (L P g) := by
  ext j
  rw [coeff_derivative,coeff_mk,coeff_mk,L]
  ring

theorem shifted_L (P : PsiTheory) (g m : ℕ) :
    cf m (PowerSeries.X * C (Bessel.b 0) * PowerSeries.mk (L P g)) =
      (Real.pi ^ 2 / 15) * m * row P g m := by
  rw [mul_assoc]
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul,coeff_C_mul,coeff_mk,L]
    norm_num [Bessel.b]
    ring

theorem delta_eq (P : PsiTheory) {g m : ℕ} (hg : 2 ≤ g) (hm : m ≤ 3 * g - 2) :
    cf m (Bessel.deltaSeries g (PowerSeries.mk (row P g))) =
      10 / Real.pi ^ 2 * residual P g m := by
  have he : ((3 * g - 2 - m : ℕ) : ℝ) + m + 2 = 3 * (g : ℝ) :=
    by exact_mod_cast (show 3 * g - 2 - m + m + 2 = 3 * g by omega)
  rw [Bessel.deltaSeries,map_sub,coeff_C_mul,coeff_C_mul,coeff_mk,derivative_row,
    K_line,add_mul,map_add,shifted_L,residual,act_eq,R]
  rw [show ((3 * g - 2 - m : ℕ) : ℝ) = 3 * (g : ℝ) - 2 - m by linarith only [he]]
  have hp := Real.pi_pos
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
