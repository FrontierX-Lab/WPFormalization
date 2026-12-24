import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Projected0

/-! Genus 6. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem five_Y_5 :
    Y P 5 5 6 = 2031746683967 / 393216 * ρ ^ 3 ∧
    Y P 5 5 7 = 1153663776265 / 131072 * ρ ^ 2 ∧
    Y P 5 5 8 = 670451166385 / 65536 * ρ ^ 1 ∧
    Y P 5 5 9 = 399069495825 / 65536 ∧
    Y P 5 6 6 = 576855137859 / 65536 * ρ ^ 2 ∧
    Y P 5 6 7 = 1340626782495 / 131072 * ρ ^ 1 ∧
    Y P 5 6 8 = 798237264825 / 131072 ∧
    Y P 5 7 7 = 797786364375 / 131072 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_five, swap_G5, five_row_11, five_row_12, five_row_13, five_row_14, five_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
