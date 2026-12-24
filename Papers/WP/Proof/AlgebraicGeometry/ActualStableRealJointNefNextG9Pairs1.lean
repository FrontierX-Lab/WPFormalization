import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Pairs0

/-! Genus 9. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_omega_6 :
    normalized P 8 [1,11] 0 = 248881392449449713318853439393 / 39450992600678400 * ρ ^ 11 ∧
    normalized P 8 [1,12] 0 = 5110462249635452341345781299 / 281792804290560 * ρ ^ 10 ∧
    normalized P 8 [1,13] 0 = 167801352015376688746567841 / 3478923509760 * ρ ^ 9 ∧
    normalized P 8 [1,14] 0 = 6813005854738549763099873 / 57982058496 * ρ ^ 8 ∧
    normalized P 8 [1,15] 0 = 3336650824467684471631525 / 12884901888 * ρ ^ 7 ∧
    normalized P 8 [1,16] 0 = 1091443684504809992553835 / 2147483648 * ρ ^ 6 ∧
    normalized P 8 [1,17] 0 = 934368969783878135414985 / 1073741824 * ρ ^ 5 ∧
    normalized P 8 [1,18] 0 = 8141160347244949373414065 / 6442450944 * ρ ^ 4 ∧
    normalized P 8 [1,19] 0 = 100269169680020159043225 / 67108864 * ρ ^ 3 ∧
    normalized P 8 [1,20] 0 = 361974460434558326730375 / 268435456 * ρ ^ 2 ∧
    normalized P 8 [1,21] 0 = 110823580637026886503875 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [1,22] 0 = 552480922673509220015625 / 2147483648 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus8_Y_6, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_7 :
    normalized P 8 [2,2] 0 = 1203457958429184889408522771035850139347 /
      6769450892989253380630118400000 * ρ ^ 19 ∧
    normalized P 8 [2,3] 0 = 36164492998764285281161481704996315507157 /
      47029869361820076118061875200000 * ρ ^ 18 ∧
    normalized P 8 [2,4] 0 = 2044710968657395956827470211750022689 / 638039199047891413893120000
      * ρ ^ 17 ∧
    normalized P 8 [2,5] 0 = 3648282973951988437272889260926491 / 284331193871609364480000 * ρ ^
      16 ∧
    normalized P 8 [2,6] 0 = 6993044212356093803007281830028149 / 142165596935804682240000 * ρ ^
      15 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus8_Y_7, genus8_Y_8, genus8_Y_9, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_8 :
    normalized P 8 [2,7] 0 = 5463775551183096071718628898989 / 30377264302522368000 * ρ ^ 14 ∧
    normalized P 8 [2,8] 0 = 123322186834364626258614052370597 / 197452217966395392000 * ρ ^ 13 ∧
    normalized P 8 [2,9] 0 = 415763848773793261781097830143 / 202890819089203200 * ρ ^ 12 ∧
    normalized P 8 [2,10] 0 = 249152887016143886601919551209 / 39450992600678400 * ρ ^ 11 ∧
    normalized P 8 [2,11] 0 = 4263779801700660346880831129 / 234827336908800 * ρ ^ 10 ∧
    normalized P 8 [2,12] 0 = 1360953566720293931087352269 / 28179280429056 * ρ ^ 9 ∧
    normalized P 8 [2,13] 0 = 6822661783656875367885833 / 57982058496 * ρ ^ 8 ∧
    normalized P 8 [2,14] 0 = 417728364523469503177685 / 1610612736 * ρ ^ 7 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus8_Y_8, genus8_Y_9, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_9 :
    normalized P 8 [2,15] 0 = 68331220956518990341295 / 134217728 * ρ ^ 6 ∧
    normalized P 8 [2,16] 0 = 936112583105057239856205 / 1073741824 * ρ ^ 5 ∧
    normalized P 8 [2,17] 0 = 339910369435535375752275 / 268435456 * ρ ^ 4 ∧
    normalized P 8 [2,18] 0 = 1205940693707135261150275 / 805306368 * ρ ^ 3 ∧
    normalized P 8 [2,19] 0 = 362870296394635470816375 / 268435456 * ρ ^ 2 ∧
    normalized P 8 [2,20] 0 = 55562164109697619749375 / 67108864 * ρ ^ 1 ∧
    normalized P 8 [2,21] 0 = 554117903185134432519375 / 2147483648 ∧
    normalized P 8 [3,3] 0 = 7362030239325920624164342349206698829 /
      2296941116572409090015232000 * ρ ^ 17 ∧
    normalized P 8 [3,4] 0 = 202710772983590574900350156980153 / 15796177437311631360000 * ρ ^
      16 ∧
    normalized P 8 [3,5] 0 = 12809777850191100596380887601033 / 260376551164477440000 * ρ ^ 15 ∧
    normalized P 8 [3,6] 0 = 38057830450212591085784539253183 / 211555947821137920000 * ρ ^ 14
      := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus8_Y_9, genus8_Y_10, genus8_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_10 :
    normalized P 8 [3,7] 0 = 52862319471180833416515072524393 / 84622379128455168000 * ρ ^ 13 ∧
    normalized P 8 [3,8] 0 = 2134696869607858248812316507307 / 1041506204657909760 * ρ ^ 12 ∧
    normalized P 8 [3,9] 0 = 99683955909948640127584542857 / 15780397040271360 * ρ ^ 11 ∧
    normalized P 8 [3,10] 0 = 25589160903480859585539766553 / 1408964021452800 * ρ ^ 10 ∧
    normalized P 8 [3,11] 0 = 8508356239245623920379342897 / 176120502681600 * ρ ^ 9 ∧
    normalized P 8 [3,12] 0 = 2948317392515363390390292991 / 25048249270272 * ρ ^ 8 ∧
    normalized P 8 [3,13] 0 = 3343007739162444874963505 / 12884901888 * ρ ^ 7 ∧
    normalized P 8 [3,14] 0 = 410150993667311211316645 / 805306368 * ρ ^ 6 ∧
    normalized P 8 [3,15] 0 = 1873075708061502666327795 / 2147483648 * ρ ^ 5 ∧
    normalized P 8 [3,16] 0 = 1360350529903657518120895 / 1073741824 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus8_Y_10, genus8_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_11 :
    normalized P 8 [3,17] 0 = 201111700939294862742025 / 134217728 * ρ ^ 3 ∧
    normalized P 8 [3,18] 0 = 726256385571011046877125 / 536870912 * ρ ^ 2 ∧
    normalized P 8 [3,19] 0 = 111218572985095726775625 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [3,20] 0 = 554688942898492064788125 / 2147483648 ∧
    normalized P 8 [4,4] 0 = 508821307987273968643017009457 / 10342735226811187200 * ρ ^ 15 ∧
    normalized P 8 [4,5] 0 = 352379580874920648580189037017 / 1958851368714240000 * ρ ^ 14 ∧
    normalized P 8 [4,6] 0 = 35240656011648132596997439839569 / 56414919418970112000 * ρ ^ 13 ∧
    normalized P 8 [4,7] 0 = 56471758559951565749394070627 / 27553074197299200 * ρ ^ 12 ∧
    normalized P 8 [4,8] 0 = 60915788802693939885126050993 / 9643575969054720 * ρ ^ 11 ∧
    normalized P 8 [4,9] 0 = 1705870575784029922233239533 / 93930934763520 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus8_Y_11, genus8_Y_12, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
