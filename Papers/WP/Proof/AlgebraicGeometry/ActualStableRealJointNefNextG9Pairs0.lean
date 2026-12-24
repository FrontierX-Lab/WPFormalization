import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Projected3

/-! Genus 9. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_omega_0 :
    normalized P 8 [0,1] 0 = 8228664833173757619529180530200216955134333 /
      4503580290087890489065605169152000000 * ρ ^ 22 ∧
    normalized P 8 [0,2] 0 = 19606425473790248077910832290841790831565261 /
      2251790145043945244532802584576000000 * ρ ^ 21 ∧
    normalized P 8 [0,3] 0 = 1439358146870993653531921083449460621869477 /
      35742700714983257849727025152000000 * ρ ^ 20 ∧
    normalized P 8 [0,4] 0 = 537234317644600672385847252145577175671989 /
      2978558392915271487477252096000000 * ρ ^ 19 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus8_Y_0, genus8_Y_1, genus8_Y_2, genus8_Y_3,
    zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_1 :
    normalized P 8 [0,5] 0 = 1112435058237568041684254630414373364957 /
      1425147556418790185395814400000 * ρ ^ 18 ∧
    normalized P 8 [0,6] 0 = 453164161601522846782858700369874107 / 139208552519539944849408000
      * ρ ^ 17 ∧
    normalized P 8 [0,7] 0 = 75685130538615511278606637387877 / 5802677425951211520000 * ρ ^ 16 ∧
    normalized P 8 [0,8] 0 = 7114126004962642406425035776229289 / 142165596935804682240000 * ρ ^
      15 ∧
    normalized P 8 [0,9] 0 = 73962851407133623898370409044983 / 403879536749445120000 * ρ ^ 14
      := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus8_Y_1, genus8_Y_2, genus8_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_2 :
    normalized P 8 [0,10] 0 = 29378543688495908622849300841943 / 46157661342793728000 * ρ ^ 13 ∧
    normalized P 8 [0,11] 0 = 2968737117221653389571789849357 / 1420235733624422400 * ρ ^ 12 ∧
    normalized P 8 [0,12] 0 = 407066683305361418314415453987 / 63121588161085440 * ρ ^ 11 ∧
    normalized P 8 [0,13] 0 = 72646067178462033175616399 / 3913788948480 * ρ ^ 10 ∧
    normalized P 8 [0,14] 0 = 773870534996892013185056629 / 15655155793920 * ρ ^ 9 ∧
    normalized P 8 [0,15] 0 = 335633788523591707708551155 / 2783138807808 * ρ ^ 8 ∧
    normalized P 8 [0,16] 0 = 3429861320268520593754045 / 12884901888 * ρ ^ 7 ∧
    normalized P 8 [0,17] 0 = 1685774163996411761549585 / 3221225472 * ρ ^ 6 ∧
    normalized P 8 [0,18] 0 = 3855617873070336885413055 / 4294967296 * ρ ^ 5 ∧
    normalized P 8 [0,19] 0 = 8415623256639857497544305 / 6442450944 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus8_Y_2, genus8_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_3 :
    normalized P 8 [0,20] 0 = 1246572334192294633198675 / 805306368 * ρ ^ 3 ∧
    normalized P 8 [0,21] 0 = 751865148989460102972375 / 536870912 * ρ ^ 2 ∧
    normalized P 8 [0,22] 0 = 115407126069577481514375 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [0,23] 0 = 577035630347887407571875 / 2147483648 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus8_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_4 :
    normalized P 8 [1,1] 0 = 357954803600263880327226929064151586950937 /
      41699817500813800824681529344000000 * ρ ^ 21 ∧
    normalized P 8 [1,2] 0 = 4965676605264059140719210469330615172688671 /
      125099452502441402474044588032000000 * ρ ^ 20 ∧
    normalized P 8 [1,3] 0 = 1587819906691020081133787881966802857051831 /
      8935675178745814462431756288000000 * ρ ^ 19 ∧
    normalized P 8 [1,4] 0 = 1338572991840420084370608473171658617447 /
      1741847013400743559928217600000 * ρ ^ 18 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus8_Y_4, genus8_Y_5, genus8_Y_6, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_5 :
    normalized P 8 [1,5] 0 = 185758192989555856749942548713736587 / 58003563549808310353920000 *
      ρ ^ 17 ∧
    normalized P 8 [1,6] 0 = 280433212301720538805317163569493 / 21871630297816104960000 * ρ ^
      16 ∧
    normalized P 8 [1,7] 0 = 291147823882331282062859552767393 / 5923566538991861760000 * ρ ^ 15 ∧
    normalized P 8 [1,8] 0 = 118281081565111910418502746042433 / 658174059887984640000 * ρ ^ 14 ∧
    normalized P 8 [1,9] 0 = 50403440754579381502597621559111 / 80775907349889024000 * ρ ^ 13 ∧
    normalized P 8 [1,10] 0 = 107682634926491951428810045811 / 52601323467571200 * ρ ^ 12 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus8_Y_5, genus8_Y_6, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
