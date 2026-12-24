import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Pairs1

/-! Genus 10. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_omega_12 :
    normalized P 9 [3,7] 0 = 23702813105619405170536763735993869 / 577688774850253946880 * ρ ^
      16 ∧
    normalized P 9 [3,8] 0 = 32734209594782818657027141206655797481 / 227464955097287491584000 *
      ρ ^ 15 ∧
    normalized P 9 [3,9] 0 = 331251050007862780168092000951322063 / 689287742719053004800 * ρ ^
      14 ∧
    normalized P 9 [3,10] 0 = 4458256232414535519347507557837999 / 2930645164621824000 * ρ ^ 13 ∧
    normalized P 9 [3,11] 0 = 17200864598459809444607084503512589 / 3787295289665126400 * ρ ^ 12 ∧
    normalized P 9 [3,12] 0 = 1283963651249161712766854308534405 / 100994541057736704 * ρ ^ 11 ∧
    normalized P 9 [3,13] 0 = 184440575085081910274269816921 / 5566277615616 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_12, genus9_Y_13, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_13 :
    normalized P 9 [3,14] 0 = 998820100757046003853980501161 / 12524124635136 * ρ ^ 9 ∧
    normalized P 9 [3,15] 0 = 3907236829495973332434445331263 / 22265110462464 * ρ ^ 8 ∧
    normalized P 9 [3,16] 0 = 35940987986249336495442384425 / 103079215104 * ρ ^ 7 ∧
    normalized P 9 [3,17] 0 = 11901443612803435418880177025 / 19327352832 * ρ ^ 6 ∧
    normalized P 9 [3,18] 0 = 32536215998872192622923609625 / 34359738368 * ρ ^ 5 ∧
    normalized P 9 [3,19] 0 = 21177444195870659183444332375 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [3,20] 0 = 8401484814645316025752094975 / 6442450944 * ρ ^ 3 ∧
    normalized P 9 [3,21] 0 = 4514363853262443767230268625 / 4294967296 * ρ ^ 2 ∧
    normalized P 9 [3,22] 0 = 616011317839427904679910625 / 1073741824 * ρ ^ 1 ∧
    normalized P 9 [3,23] 0 = 341540978095910691126153125 / 2147483648 ∧
    normalized P 9 [4,4] 0 = 24431872832883863775260085713929266830798347 /
      8360865664323569087655444480000 * ρ ^ 18 ∧
    normalized P 9 [4,5] 0 = 43599310950956055566506147965975892727 / 3899399230239214141440000
      * ρ ^ 17 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus9_Y_13, genus9_Y_14, genus9_Y_15, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_14 :
    normalized P 9 [4,6] 0 = 5656266515214281537219034752458969223 / 137857548543810600960000 *
      ρ ^ 16 ∧
    normalized P 9 [4,7] 0 = 1818534912810610499924553937975468661 / 12636941949849305088000 * ρ
      ^ 15 ∧
    normalized P 9 [4,8] 0 = 202427042206116271932868072184538971 / 421231398328310169600 * ρ ^
      14 ∧
    normalized P 9 [4,9] 0 = 36408222414313603991253765753334081 / 23933602177744896000 * ρ ^ 13 ∧
    normalized P 9 [4,10] 0 = 1911153750456331402346625279380773 / 420810587740569600 * ρ ^ 12 ∧
    normalized P 9 [4,11] 0 = 445806068997767811383028699014531 / 35067548978380800 * ρ ^ 11 ∧
    normalized P 9 [4,12] 0 = 2213201069208557969916565298077 / 66795331387392 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_14, genus9_Y_15, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_15 :
    normalized P 9 [4,13] 0 = 110974904755079584241117942159 / 1391569403904 * ρ ^ 9 ∧
    normalized P 9 [4,14] 0 = 108528400525818613642512849133 / 618475290624 * ρ ^ 8 ∧
    normalized P 9 [4,15] 0 = 11979541000336892048238470435 / 34359738368 * ρ ^ 7 ∧
    normalized P 9 [4,16] 0 = 10578221465881128744484401635 / 17179869184 * ρ ^ 6 ∧
    normalized P 9 [4,17] 0 = 8133270774889538176491105975 / 8589934592 * ρ ^ 5 ∧
    normalized P 9 [4,18] 0 = 21174953873894248511216508375 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [4,19] 0 = 1400045002138561567700136225 / 1073741824 * ρ ^ 3 ∧
    normalized P 9 [4,20] 0 = 2256777761853298752224281125 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [4,21] 0 = 615873811476451386829595625 / 1073741824 * ρ ^ 1 ∧
    normalized P 9 [4,22] 0 = 341445487566065887063434375 / 2147483648 ∧
    normalized P 9 [5,5] 0 = 404020199823879267362337938730125297 / 9846967753129328640000 * ρ ^
      16 ∧
    normalized P 9 [5,6] 0 = 4959659503471877795525213351638101911 / 34464387135952650240000 * ρ
      ^ 15 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_15, genus9_Y_16, genus9_Y_17, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_16 :
    normalized P 9 [5,7] 0 = 92012690893422033064415329700328239 / 191468817421959168000 * ρ ^
      14 ∧
    normalized P 9 [5,8] 0 = 24272273528123785582777317451153789 / 15955734785163264000 * ρ ^ 13 ∧
    normalized P 9 [5,9] 0 = 5733496068091941196047127029301159 / 1262431763221708800 * ρ ^ 12 ∧
    normalized P 9 [5,10] 0 = 445809265249949211543789356462003 / 35067548978380800 * ρ ^ 11 ∧
    normalized P 9 [5,11] 0 = 432269510188586885985661419709 / 13045963161600 * ρ ^ 10 ∧
    normalized P 9 [5,12] 0 = 1498176385950706362543163704205 / 18786186952704 * ρ ^ 9 ∧
    normalized P 9 [5,13] 0 = 108529715729198832961708198933 / 618475290624 * ρ ^ 8 ∧
    normalized P 9 [5,14] 0 = 2994928899675320588150559345 / 8589934592 * ρ ^ 7 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_16, genus9_Y_17, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
