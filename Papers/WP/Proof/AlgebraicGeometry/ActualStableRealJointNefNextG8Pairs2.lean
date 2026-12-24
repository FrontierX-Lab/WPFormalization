import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Pairs1

/-! Genus 8. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_omega_12 :
    normalized P 7 [8,10] 0 = 18313575397878705945 / 8388608 * ρ ^ 2 ∧
    normalized P 7 [8,11] 0 = 3194703253296930375 / 2097152 * ρ ^ 1 ∧
    normalized P 7 [8,12] 0 = 18193550616590724375 / 33554432 ∧
    normalized P 7 [9,9] 0 = 36627037042166035465 / 16777216 * ρ ^ 2 ∧
    normalized P 7 [9,10] 0 = 6389343921486150625 / 4194304 * ρ ^ 1 ∧
    normalized P 7 [9,11] 0 = 4548407426915226875 / 8388608 ∧
    normalized P 7 [10,10] 0 = 4548276754712315625 / 8388608 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus7_Y_12, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
