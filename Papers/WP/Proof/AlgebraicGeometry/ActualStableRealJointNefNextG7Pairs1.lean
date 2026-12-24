import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Pairs0

/-! Genus 7. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_omega_6 :
    normalized P 6 [3,13] 0 = 3866899390979625 / 1048576 * ρ ^ 1 ∧
    normalized P 6 [3,14] 0 = 6416722616679375 / 4194304 ∧
    normalized P 6 [4,4] 0 = 3825609894056744797 / 142690222080 * ρ ^ 9 ∧
    normalized P 6 [4,5] 0 = 470391394524248153 / 5662310400 * ρ ^ 8 ∧
    normalized P 6 [4,6] 0 = 19644555994666647 / 83886080 * ρ ^ 7 ∧
    normalized P 6 [4,7] 0 = 14878849196849869 / 25165824 * ρ ^ 6 ∧
    normalized P 6 [4,8] 0 = 5492935079134613 / 4194304 * ρ ^ 5 ∧
    normalized P 6 [4,9] 0 = 10378600412562525 / 4194304 * ρ ^ 4 ∧
    normalized P 6 [4,10] 0 = 62726079124709 / 16384 * ρ ^ 3 ∧
    normalized P 6 [4,11] 0 = 2384059980607305 / 524288 * ρ ^ 2 ∧
    normalized P 6 [4,12] 0 = 3864166503322125 / 1048576 * ρ ^ 1 ∧
    normalized P 6 [4,13] 0 = 6409890397535625 / 4194304 ∧
    normalized P 6 [5,5] 0 = 61391310840211 / 262144 * ρ ^ 7 ∧
    normalized P 6 [5,6] 0 = 22319317385488189 / 37748736 * ρ ^ 6 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus6_Y_6, genus6_Y_7, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_7 :
    normalized P 6 [5,7] 0 = 5493258906325817 / 4194304 * ρ ^ 5 ∧
    normalized P 6 [5,8] 0 = 2594873001730581 / 1048576 * ρ ^ 4 ∧
    normalized P 6 [5,9] 0 = 6022415761114753 / 1572864 * ρ ^ 3 ∧
    normalized P 6 [5,10] 0 = 2384468997135225 / 524288 * ρ ^ 2 ∧
    normalized P 6 [5,11] 0 = 483147208969425 / 131072 * ρ ^ 1 ∧
    normalized P 6 [5,12] 0 = 6412167803916875 / 4194304 ∧
    normalized P 6 [6,6] 0 = 21973072037289373 / 16777216 * ρ ^ 5 ∧
    normalized P 6 [6,7] 0 = 20758854966461469 / 8388608 * ρ ^ 4 ∧
    normalized P 6 [6,8] 0 = 4014940870771831 / 1048576 * ρ ^ 3 ∧
    normalized P 6 [6,9] 0 = 9537801034186425 / 2097152 * ρ ^ 2 ∧
    normalized P 6 [6,10] 0 = 1932575765545425 / 524288 * ρ ^ 1 ∧
    normalized P 6 [6,11] 0 = 3206334416660375 / 2097152 ∧
    normalized P 6 [7,7] 0 = 250929629505555 / 65536 * ρ ^ 3 ∧
    normalized P 6 [7,8] 0 = 4768849579298805 / 1048576 * ρ ^ 2 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus6_Y_7, genus6_Y_8, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_8 :
    normalized P 6 [7,9] 0 = 1932478671648525 / 524288 * ρ ^ 1 ∧
    normalized P 6 [7,10] 0 = 3205768035595125 / 2097152 ∧
    normalized P 6 [8,8] 0 = 966300019509825 / 262144 * ρ ^ 1 ∧
    normalized P 6 [8,9] 0 = 3206172593498875 / 2097152 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus6_Y_8, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
