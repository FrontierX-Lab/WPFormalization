import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropBessel

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

local notation "cf" => PowerSeries.coeff
local notation "K₀" => Bessel.K 0
local notation "K₁" => Bessel.K 1
local notation "K₂" => Bessel.K 2
local notation "C₀" => Real.pi ^ 2 / 30

variable (P : PsiTheory) {g k m : ℕ}

theorem series_act (g m : ℕ) :
    series (row P g) Bessel.d (m + 1) = act Bessel.D (L P g) m / row P g m := by
  rw [series,Nat.add_sub_cancel,act,Finset.sum_range_succ']
  rw [show cf 0 Bessel.D = 0 from Bessel.d_zero,zero_mul,add_zero,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ht := Finset.mem_range.mp hj
  rw [Bessel.d,shift,L,Nat.add_sub_cancel,
    show m + 1 - (j + 1) = m - (j + 1) + 1 by omega,Nat.cast_add,Nat.cast_one,← mul_div_assoc]

theorem residual_error (hg : 2 ≤ g) (hm : m < 3 * g - 2) :
    error (row P g) Bessel.d (C₀) (3 * g - 2) (m + 1) =
      residual P g m / row P g m := by
  have hp := row_positive P hg m
  rw [error,slope,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,series_act,residual,
    act_sub,Pi.sub_apply,act_one,L,R,
    show 3 * g - 2 - m = 3 * g - 2 - (m + 1) + 1 by omega,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression
