import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveMarkedRest

/-! The required type-four two-point coefficients from the restored projections. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_omega_0 :
    normalized P 4 [0,1] 0 = 70726245137/12039487488 * ρ ^ 10 ∧
    normalized P 4 [0,2] 0 = 5652202930679/210691031040 * ρ ^ 9 ∧
    normalized P 4 [0,3] 0 = 15253048628171/133772083200 * ρ ^ 8 ∧
    normalized P 4 [0,4] 0 = 275930395973/619315200 * ρ ^ 7 ∧
    normalized P 4 [0,5] 0 = 6976623379/4423680 * ρ ^ 6 ∧
    normalized P 4 [0,6] 0 = 1948233001/393216 * ρ ^ 5 ∧
    normalized P 4 [0,7] 0 = 2641163525/196608 * ρ ^ 4 ∧
    normalized P 4 [0,8] 0 = 741788047/24576 * ρ ^ 3 ∧
    normalized P 4 [0,9] 0 = 863318599/16384 * ρ ^ 2 ∧
    normalized P 4 [0,10] 0 = 260275015/4096 * ρ ^ 1 ∧
    normalized P 4 [0,11] 0 = 1301375075/32768 := by
  simp (disch := decide) only [two_point_from_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,four_Y_0,zero_add]
  repeat' constructor
  all_goals ring

theorem four_omega_1 :
    normalized P 4 [1,1] 0 = 18239563926361/702303436800 * ρ ^ 9 ∧
    normalized P 4 [1,2] 0 = 2743831363/24883200 * ρ ^ 8 ∧
    normalized P 4 [1,3] 0 = 798137682887/1857945600 * ρ ^ 7 ∧
    normalized P 4 [1,4] 0 = 4465379809/2949120 * ρ ^ 6 ∧
    normalized P 4 [1,5] 0 = 465396173/98304 * ρ ^ 5 ∧
    normalized P 4 [1,6] 0 = 2509164229/196608 * ρ ^ 4 ∧
    normalized P 4 [1,7] 0 = 58318403/2048 * ρ ^ 3 ∧
    normalized P 4 [1,8] 0 = 403791531/8192 * ρ ^ 2 ∧
    normalized P 4 [1,9] 0 = 240875635/4096 * ρ ^ 1 ∧
    normalized P 4 [1,10] 0 = 1188212025/32768 := by
  simp (disch := decide) only [two_point_from_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,four_Y_1,zero_add]
  repeat' constructor
  all_goals ring

theorem four_omega_2 :
    normalized P 4 [2,2] 0 = 2223110269/5160960 * ρ ^ 7 ∧
    normalized P 4 [2,3] 0 = 5043377833/3317760 * ρ ^ 6 ∧
    normalized P 4 [2,4] 0 = 467464817/98304 * ρ ^ 5 ∧
    normalized P 4 [2,5] 0 = 105129585/8192 * ρ ^ 4 ∧
    normalized P 4 [2,6] 0 = 704596607/24576 * ρ ^ 3 ∧
    normalized P 4 [2,7] 0 = 407230395/8192 * ρ ^ 2 ∧
    normalized P 4 [2,8] 0 = 121756635/2048 * ρ ^ 1 ∧
    normalized P 4 [2,9] 0 = 1204378175/32768 := by
  simp (disch := decide) only [two_point_from_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,four_Y_2,zero_add]
  repeat' constructor
  all_goals ring

theorem four_omega_3 :
    normalized P 4 [3,3] 0 = 935714927/196608 * ρ ^ 5 ∧
    normalized P 4 [3,4] 0 = 1262255827/98304 * ρ ^ 4 ∧
    normalized P 4 [3,5] 0 = 352626197/12288 * ρ ^ 3 ∧
    normalized P 4 [3,6] 0 = 815383569/16384 * ρ ^ 2 ∧
    normalized P 4 [3,7] 0 = 243888645/4096 * ρ ^ 1 ∧
    normalized P 4 [3,8] 0 = 1208632425/32768 ∧
    normalized P 4 [4,4] 0 = 29361045/1024 * ρ ^ 3 ∧
    normalized P 4 [4,5] 0 = 203678937/4096 * ρ ^ 2 ∧
    normalized P 4 [4,6] 0 = 243468225/4096 * ρ ^ 1 ∧
    normalized P 4 [4,7] 0 = 1203377175/32768 ∧
    normalized P 4 [5,5] 0 = 60945885/1024 * ρ ^ 1 ∧
    normalized P 4 [5,6] 0 = 1206530325/32768 := by
  simp (disch := decide) only [two_point_from_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,four_Y_3,zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
