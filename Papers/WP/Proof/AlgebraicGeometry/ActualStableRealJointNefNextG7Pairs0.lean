import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Projected1

/-! Genus 7. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_omega_0 :
    normalized P 6 [0,1] 0 = 401855157062276299206226211 / 256564475720085012480000 * ρ ^ 16 ∧
    normalized P 6 [0,2] 0 = 2571123920941347864181807 / 349067313904877568000 * ρ ^ 15 ∧
    normalized P 6 [0,3] 0 = 9756140647751993274343 / 293827705307136000 * ρ ^ 14 ∧
    normalized P 6 [0,4] 0 = 2332003018762973459227 / 16323761405952000 * ρ ^ 13 ∧
    normalized P 6 [0,5] 0 = 92383812520394438033087 / 158214918242304000 * ρ ^ 12 ∧
    normalized P 6 [0,6] 0 = 71328567835675535048981 / 31642983648460800 * ρ ^ 11 ∧
    normalized P 6 [0,7] 0 = 69888426818487564187 / 8561413324800 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus6_Y_0, genus6_Y_1, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_1 :
    normalized P 6 [0,8] 0 = 176616052738999229693 / 6421059993600 * ρ ^ 9 ∧
    normalized P 6 [0,9] 0 = 208852449833752805113 / 2446118092800 * ρ ^ 8 ∧
    normalized P 6 [0,10] 0 = 546233067670619227 / 2264924160 * ρ ^ 7 ∧
    normalized P 6 [0,11] 0 = 207325050272775281 / 339738624 * ρ ^ 6 ∧
    normalized P 6 [0,12] 0 = 45470960308184815 / 33554432 * ρ ^ 5 ∧
    normalized P 6 [0,13] 0 = 43078914308920815 / 16777216 * ρ ^ 4 ∧
    normalized P 6 [0,14] 0 = 8358085620769885 / 2097152 * ρ ^ 3 ∧
    normalized P 6 [0,15] 0 = 19926186095640825 / 4194304 * ρ ^ 2 ∧
    normalized P 6 [0,16] 0 = 4053828906752625 / 1048576 * ρ ^ 1 ∧
    normalized P 6 [0,17] 0 = 6756381511254375 / 4194304 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus6_Y_1, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_2 :
    normalized P 6 [1,1] 0 = 2450764812160813161193949 / 339370999629742080000 * ρ ^ 15 ∧
    normalized P 6 [1,2] 0 = 717117799868146267627 / 22037077898035200 * ρ ^ 14 ∧
    normalized P 6 [1,3] 0 = 30822269094878375317927 / 220370778980352000 * ρ ^ 13 ∧
    normalized P 6 [1,4] 0 = 2007133757570193319703 / 3515887072051200 * ρ ^ 12 ∧
    normalized P 6 [1,5] 0 = 1934209739390857645303 / 878971768012800 * ρ ^ 11 ∧
    normalized P 6 [1,6] 0 = 4257006706520006261 / 535088332800 * ρ ^ 10 ∧
    normalized P 6 [1,7] 0 = 114539405955671028421 / 4280706662400 * ρ ^ 9 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus6_Y_2, genus6_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_3 :
    normalized P 6 [1,8] 0 = 2815984739774631727 / 33973862400 * ρ ^ 8 ∧
    normalized P 6 [1,9] 0 = 529059761368112851 / 2264924160 * ρ ^ 7 ∧
    normalized P 6 [1,10] 0 = 133527809924954683 / 226492416 * ρ ^ 6 ∧
    normalized P 6 [1,11] 0 = 49277015543874071 / 37748736 * ρ ^ 5 ∧
    normalized P 6 [1,12] 0 = 41362647439670895 / 16777216 * ρ ^ 4 ∧
    normalized P 6 [1,13] 0 = 499721670653205 / 131072 * ρ ^ 3 ∧
    normalized P 6 [1,14] 0 = 9490991445710775 / 2097152 * ρ ^ 2 ∧
    normalized P 6 [1,15] 0 = 3843240392116125 / 1048576 * ρ ^ 1 ∧
    normalized P 6 [1,16] 0 = 6370302567754125 / 4194304 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus6_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_4 :
    normalized P 6 [2,2] 0 = 1727668105485505733071 / 12340763622899712 * ρ ^ 13 ∧
    normalized P 6 [2,3] 0 = 1205845103323230611009 / 2109532243230720 * ρ ^ 12 ∧
    normalized P 6 [2,4] 0 = 645637046741868358549 / 292990589337600 * ρ ^ 11 ∧
    normalized P 6 [2,5] 0 = 180473765877060703 / 22649241600 * ρ ^ 10 ∧
    normalized P 6 [2,6] 0 = 172111132976718526963 / 6421059993600 * ρ ^ 9 ∧
    normalized P 6 [2,7] 0 = 564307652062567739 / 6794772480 * ρ ^ 8 ∧
    normalized P 6 [2,8] 0 = 11046570622436561 / 47185920 * ρ ^ 7 ∧
    normalized P 6 [2,9] 0 = 100397396229350719 / 169869312 * ρ ^ 6 ∧
    normalized P 6 [2,10] 0 = 49417459983595019 / 37748736 * ρ ^ 5 ∧
    normalized P 6 [2,11] 0 = 7780671709507177 / 3145728 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus6_Y_4, genus6_Y_5, zero_add]
  repeat' constructor
  all_goals ring

theorem genus6_omega_5 :
    normalized P 6 [2,12] 0 = 72226810627296325 / 18874368 * ρ ^ 3 ∧
    normalized P 6 [2,13] 0 = 9531308789177175 / 2097152 * ρ ^ 2 ∧
    normalized P 6 [2,14] 0 = 1930960815658875 / 524288 * ρ ^ 1 ∧
    normalized P 6 [2,15] 0 = 6405400653526875 / 4194304 ∧
    normalized P 6 [3,3] 0 = 14946276715142745357839 / 6780639353241600 * ρ ^ 11 ∧
    normalized P 6 [3,4] 0 = 68237519541235793953 / 8561413324800 * ρ ^ 10 ∧
    normalized P 6 [3,5] 0 = 86083294517703446293 / 3210529996800 * ρ ^ 9 ∧
    normalized P 6 [3,6] 0 = 67741766185973663861 / 815372697600 * ρ ^ 8 ∧
    normalized P 6 [3,7] 0 = 176818992580616551 / 754974720 * ρ ^ 7 ∧
    normalized P 6 [3,8] 0 = 16740981887145593 / 28311552 * ρ ^ 6 ∧
    normalized P 6 [3,9] 0 = 32963500766458823 / 25165824 * ρ ^ 5 ∧
    normalized P 6 [3,10] 0 = 10381130274992477 / 4194304 * ρ ^ 4 ∧
    normalized P 6 [3,11] 0 = 18071206019117251 / 4718592 * ρ ^ 3 ∧
    normalized P 6 [3,12] 0 = 19081594415608725 / 4194304 * ρ ^ 2 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus6_Y_5, genus6_Y_6, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
