import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Pairs3

/-! Genus 10. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_omega_22 :
    normalized P 9 [12,12] 0 = 18054981986779897743024065625 / 17179869184 * ρ ^ 2 ∧
    normalized P 9 [12,13] 0 = 2463623102713267320316115625 / 4294967296 * ρ ^ 1 ∧
    normalized P 9 [12,14] 0 = 1365870073294620188122953125 / 8589934592 ∧
    normalized P 9 [13,13] 0 = 1365867956323262899053421875 / 8589934592 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus9_Y_22, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
