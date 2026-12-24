import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Projected1

/-! Genus 6. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem five_omega_0 :
    normalized P 5 [0,1] 0 = 1333969300247433001961 / 17354198844702720000 * ρ ^ 13 ∧
    normalized P 5 [0,2] 0 = 27265508288173067377 / 76282192723968000 * ρ ^ 12 ∧
    normalized P 5 [0,3] 0 = 1335614874712607261 / 847579919155200 * ρ ^ 11 ∧
    normalized P 5 [0,4] 0 = 21003173757852809 / 3210529996800 * ρ ^ 10 ∧
    normalized P 5 [0,5] 0 = 1273141965049441 / 50164531200 * ρ ^ 9 ∧
    normalized P 5 [0,6] 0 = 9285057049956493 / 101921587200 * ρ ^ 8 ∧
    normalized P 5 [0,7] 0 = 9402189091373 / 31457280 * ρ ^ 7 ∧
    normalized P 5 [0,8] 0 = 462644370019 / 524288 * ρ ^ 6 ∧
    normalized P 5 [0,9] 0 = 7225140354601 / 3145728 * ρ ^ 5 ∧
    normalized P 5 [0,10] 0 = 24180940975373 / 4718592 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, five_Y_0, five_Y_1, zero_add]
  repeat' constructor
  all_goals ring

theorem five_omega_1 :
    normalized P 5 [0,11] 0 = 5550245712011 / 589824 * ρ ^ 3 ∧
    normalized P 5 [0,12] 0 = 6990057349275 / 524288 * ρ ^ 2 ∧
    normalized P 5 [0,13] 0 = 1698294472875 / 131072 * ρ ^ 1 ∧
    normalized P 5 [0,14] 0 = 1698294472875 / 262144 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    five_Y_1, zero_add]
  repeat' constructor
  all_goals ring

theorem five_omega_2 :
    normalized P 5 [1,1] 0 = 103459516577811119839 / 296652971704320000 * ρ ^ 12 ∧
    normalized P 5 [1,2] 0 = 22792697163251567591 / 14832648585216000 * ρ ^ 11 ∧
    normalized P 5 [1,3] 0 = 3833971660458281 / 601974374400 * ρ ^ 10 ∧
    normalized P 5 [1,4] 0 = 91605521229823 / 3715891200 * ρ ^ 9 ∧
    normalized P 5 [1,5] 0 = 374872663008227 / 4246732800 * ρ ^ 8 ∧
    normalized P 5 [1,6] 0 = 136271550175267 / 471859200 * ρ ^ 7 ∧
    normalized P 5 [1,7] 0 = 13367583144721 / 15728640 * ρ ^ 6 ∧
    normalized P 5 [1,8] 0 = 1155508820479 / 524288 * ρ ^ 5 ∧
    normalized P 5 [1,9] 0 = 23104363866701 / 4718592 * ρ ^ 4 ∧
    normalized P 5 [1,10] 0 = 293157287423 / 32768 * ρ ^ 3 ∧
    normalized P 5 [1,11] 0 = 825882368311 / 65536 * ρ ^ 2 ∧
    normalized P 5 [1,12] 0 = 1594184466875 / 131072 * ρ ^ 1 ∧
    normalized P 5 [1,13] 0 = 1581170716125 / 262144 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, five_Y_2, zero_add]
  repeat' constructor
  all_goals ring

theorem five_omega_3 :
    normalized P 5 [2,2] 0 = 639949676749247 / 100329062400 * ρ ^ 10 ∧
    normalized P 5 [2,3] 0 = 424892819083031 / 17199267840 * ρ ^ 9 ∧
    normalized P 5 [2,4] 0 = 15029334826883 / 169869312 * ρ ^ 8 ∧
    normalized P 5 [2,5] 0 = 3415903160291 / 11796480 * ρ ^ 7 ∧
    normalized P 5 [2,6] 0 = 20113381064933 / 23592960 * ρ ^ 6 ∧
    normalized P 5 [2,7] 0 = 1159660456071 / 524288 * ρ ^ 5 ∧
    normalized P 5 [2,8] 0 = 322245654835 / 65536 * ρ ^ 4 ∧
    normalized P 5 [2,9] 0 = 5303016133415 / 589824 * ρ ^ 3 ∧
    normalized P 5 [2,10] 0 = 830747732815 / 65536 * ρ ^ 2 ∧
    normalized P 5 [2,11] 0 = 200672036565 / 16384 * ρ ^ 1 ∧
    normalized P 5 [2,12] 0 = 1594184466875 / 262144 ∧
    normalized P 5 [3,3] 0 = 2706543742892333 / 30576476160 * ρ ^ 8 ∧
    normalized P 5 [3,4] 0 = 13669067246009 / 47185920 * ρ ^ 7 ∧
    normalized P 5 [3,5] 0 = 503093462879 / 589824 * ρ ^ 6 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    five_Y_3, five_Y_4, zero_add]
  repeat' constructor
  all_goals ring

theorem five_omega_4 :
    normalized P 5 [3,6] 0 = 2320722297621 / 1048576 * ρ ^ 5 ∧
    normalized P 5 [3,7] 0 = 7739427229625 / 1572864 * ρ ^ 4 ∧
    normalized P 5 [3,8] 0 = 1769244471995 / 196608 * ρ ^ 3 ∧
    normalized P 5 [3,9] 0 = 1663365889185 / 131072 * ρ ^ 2 ∧
    normalized P 5 [3,10] 0 = 401966469905 / 32768 * ρ ^ 1 ∧
    normalized P 5 [3,11] 0 = 399522148025 / 65536 ∧
    normalized P 5 [4,4] 0 = 447099873549 / 524288 * ρ ^ 6 ∧
    normalized P 5 [4,5] 0 = 580060596129 / 262144 * ρ ^ 5 ∧
    normalized P 5 [4,6] 0 = 2579037986707 / 524288 * ρ ^ 4 ∧
    normalized P 5 [4,7] 0 = 294739750305 / 32768 * ρ ^ 3 ∧
    normalized P 5 [4,8] 0 = 831128403105 / 65536 * ρ ^ 2 ∧
    normalized P 5 [4,9] 0 = 401513817705 / 32768 * ρ ^ 1 ∧
    normalized P 5 [4,10] 0 = 398730006675 / 65536 ∧
    normalized P 5 [5,5] 0 = 161211269835 / 32768 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    five_Y_4, five_Y_5, zero_add]
  repeat' constructor
  all_goals ring

theorem five_omega_5 :
    normalized P 5 [5,6] 0 = 589593529525 / 65536 * ρ ^ 3 ∧
    normalized P 5 [5,7] 0 = 831354348825 / 65536 * ρ ^ 2 ∧
    normalized P 5 [5,8] 0 = 200868582915 / 16384 * ρ ^ 1 ∧
    normalized P 5 [5,9] 0 = 399069495825 / 65536 ∧
    normalized P 5 [6,6] 0 = 3325341980961 / 262144 * ρ ^ 2 ∧
    normalized P 5 [6,7] 0 = 803352935385 / 65536 * ρ ^ 1 ∧
    normalized P 5 [6,8] 0 = 798237264825 / 131072 ∧
    normalized P 5 [7,7] 0 = 797786364375 / 131072 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    five_Y_5, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
