import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Projected2

/-! Genus 8. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_omega_0 :
    normalized P 7 [0,1] 0 = 1076111060921224709693812562063198648779 /
      23456147344207762963883360256000000 * ρ ^ 19 ∧
    normalized P 7 [0,2] 0 = 5367987978824685264963409089845693627 /
      24690681414955539961982484480000 * ρ ^ 18 ∧
    normalized P 7 [0,3] 0 = 29990638378796149017700472991623623 / 30147352155012869306449920000
      * ρ ^ 17 ∧
    normalized P 7 [0,4] 0 = 3270641259783252082128480083063 / 746369383912974581760000 * ρ ^ 16 ∧
    normalized P 7 [0,5] 0 = 493778031685649331725853003719 / 26656049425463377920000 * ρ ^ 15
      := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus7_Y_0, genus7_Y_1, genus7_Y_2, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_1 :
    normalized P 7 [0,6] 0 = 221722811468285372656096389829 / 2961783269495930880000 * ρ ^ 14 ∧
    normalized P 7 [0,7] 0 = 42646499697997272481637958077 / 148089163474796544000 * ρ ^ 13 ∧
    normalized P 7 [0,8] 0 = 434629281745231228400098981 / 414235422307123200 * ρ ^ 12 ∧
    normalized P 7 [0,9] 0 = 248515900927550696559909793 / 69039237051187200 * ρ ^ 11 ∧
    normalized P 7 [0,10] 0 = 14237720003085613367001701 / 1232843518771200 * ρ ^ 10 ∧
    normalized P 7 [0,11] 0 = 132398641087747640029441 / 3852635996160 * ρ ^ 9 ∧
    normalized P 7 [0,12] 0 = 294029185698518449684799 / 3131031158784 * ρ ^ 8 ∧
    normalized P 7 [0,13] 0 = 1124626262100368747915 / 4831838208 * ρ ^ 7 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus7_Y_1, genus7_Y_2, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_2 :
    normalized P 7 [0,14] 0 = 622211597012229765995 / 1207959552 * ρ ^ 6 ∧
    normalized P 7 [0,15] 0 = 267654389065636093565 / 268435456 * ρ ^ 5 ∧
    normalized P 7 [0,16] 0 = 220307822392582345135 / 134217728 * ρ ^ 4 ∧
    normalized P 7 [0,17] 0 = 37011934082681783225 / 16777216 * ρ ^ 3 ∧
    normalized P 7 [0,18] 0 = 152298684276732868875 / 67108864 * ρ ^ 2 ∧
    normalized P 7 [0,19] 0 = 26648519956689505875 / 16777216 * ρ ^ 1 ∧
    normalized P 7 [0,20] 0 = 19034657111921075625 / 33554432 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus7_Y_2, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_3 :
    normalized P 7 [1,1] 0 = 43999260266662445565449827258931193889 /
      205755678457962833016520704000000 * ρ ^ 18 ∧
    normalized P 7 [1,2] 0 = 24575797656356755556118216357672437 / 25122793462510724422041600000
      * ρ ^ 17 ∧
    normalized P 7 [1,3] 0 = 106057441222046492896703131925263 / 24630189669128161198080000 * ρ
      ^ 16 ∧
    normalized P 7 [1,4] 0 = 888697685725035263690122157863 / 48869423946682859520000 * ρ ^ 15 ∧
    normalized P 7 [1,5] 0 = 54361858434968797658459741537 / 740445817373982720000 * ρ ^ 14 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus7_Y_3, genus7_Y_4, genus7_Y_5, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_4 :
    normalized P 7 [1,6] 0 = 29841632069470864249103265677 / 105777973910568960000 * ρ ^ 13 ∧
    normalized P 7 [1,7] 0 = 7796655319614299828003241677 / 7594316075630592000 * ρ ^ 12 ∧
    normalized P 7 [1,8] 0 = 445222655359559018016897007 / 126571934593843200 * ρ ^ 11 ∧
    normalized P 7 [1,9] 0 = 496186679746028244270017 / 44030125670400 * ρ ^ 10 ∧
    normalized P 7 [1,10] 0 = 1719915553448823534517283 / 51368479948800 * ρ ^ 9 ∧
    normalized P 7 [1,11] 0 = 29789291436886766287511 / 326149079040 * ρ ^ 8 ∧
    normalized P 7 [1,12] 0 = 9825924575950442175011 / 43486543872 * ρ ^ 7 ∧
    normalized P 7 [1,13] 0 = 401853093615336245885 / 805306368 * ρ ^ 6 ∧
    normalized P 7 [1,14] 0 = 129350325543369372515 / 134217728 * ρ ^ 5 ∧
    normalized P 7 [1,15] 0 = 212396659147197369455 / 134217728 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus7_Y_4, genus7_Y_5, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_5 :
    normalized P 7 [1,16] 0 = 17791026237614244615 / 8388608 * ρ ^ 3 ∧
    normalized P 7 [1,17] 0 = 36488513989680377625 / 16777216 * ρ ^ 2 ∧
    normalized P 7 [1,18] 0 = 25448586600290728875 / 16777216 * ρ ^ 1 ∧
    normalized P 7 [1,19] 0 = 18106137252802974375 / 33554432 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus7_Y_5, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_6 :
    normalized P 7 [2,2] 0 = 35375254015465063935705508386197 / 8210063223042720399360000 * ρ ^
      16 ∧
    normalized P 7 [2,3] 0 = 640426587472616159107696913617 / 35185985241611658854400 * ρ ^ 15 ∧
    normalized P 7 [2,4] 0 = 10882556087709350822192879287 / 148089163474796544000 * ρ ^ 14 ∧
    normalized P 7 [2,5] 0 = 387234663690715584718179041 / 1371195958099968000 * ρ ^ 13 ∧
    normalized P 7 [2,6] 0 = 477885884103552005113226939 / 464958127079424000 * ρ ^ 12 ∧
    normalized P 7 [2,7] 0 = 445775461840925592792445087 / 126571934593843200 * ρ ^ 11 ∧
    normalized P 7 [2,8] 0 = 2862597127879217033411 / 253671505920 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus7_Y_6, genus7_Y_7, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
