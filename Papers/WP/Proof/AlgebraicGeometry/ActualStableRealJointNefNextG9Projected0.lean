import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Initial

/-! Genus 9. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_Y_0 :
    Y P 8 0 1 = 51097859613695448671965042407064732635199 /
      4003182480078124879169426817024000000 * ρ ^ 22 ∧
    Y P 8 0 2 = 76266289515511707610921742676426503193427 / 400318248007812487916942681702400000
      * ρ ^ 21 ∧
    Y P 8 0 3 = 33794578058810733778352590807987366047637 / 21995508132297389445985861632000000
      * ρ ^ 20 ∧
    Y P 8 0 4 = 2154777001848839689301678049169851949764337 /
      214456204289899547098362150912000000 * ρ ^ 19 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus8, swap_G8, projected_G_zero,
    projected_G_one, genus8_row_4, genus8_row_5, genus8_row_6, genus8_row_7, genus8_row_8,
    genus8_row_9, genus8_row_10, genus8_row_11, genus8_row_12, genus8_row_13, genus8_row_14,
    genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19, genus8_row_20,
    genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, genus8_bottom, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_1 :
    Y P 8 0 5 = 121070041700439925329108019779386777021 / 2072941900245512996939366400000 * ρ ^
      18 ∧
    Y P 8 0 6 = 273086528600661308699920568652797020517 / 877013880873101652551270400000 * ρ ^
      17 ∧
    Y P 8 0 7 = 11379239807147962488084683554279200571 / 7369864545152114727321600000 * ρ ^ 16 ∧
    Y P 8 0 8 = 1246882708051312750269343985311150639 / 174010690649424931061760000 * ρ ^ 15 ∧
    Y P 8 0 9 = 106422328407275529535687857169131349 / 3411974326459312373760000 * ρ ^ 14 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus8, swap_G8, projected_G_zero, projected_G_one,
    genus8_row_7, genus8_row_8, genus8_row_9, genus8_row_10, genus8_row_11, genus8_row_12,
    genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18,
    genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_2 :
    Y P 8 0 10 = 477296213508182192558455201932151 / 3749422336768475136000 * ρ ^ 13 ∧
    Y P 8 0 11 = 143578794271592096510295677311303 / 295409032593879859200 * ρ ^ 12 ∧
    Y P 8 0 12 = 14191027775902566846055005851249 / 8205806460941107200 * ρ ^ 11 ∧
    Y P 8 0 13 = 240022823700956725978315800227 / 42081058774056960 * ρ ^ 10 ∧
    Y P 8 0 14 = 17348193738586481182181388577 / 1001929970810880 * ρ ^ 9 ∧
    Y P 8 0 15 = 3202204192998622596966727795 / 66795331387392 * ρ ^ 8 ∧
    Y P 8 0 16 = 999133718047759511107712393 / 8349416423424 * ρ ^ 7 ∧
    Y P 8 0 17 = 9113728351415608227425657 / 34359738368 * ρ ^ 6 ∧
    Y P 8 0 18 = 79117439176579558527118885 / 154618822656 * ρ ^ 5 ∧
    Y P 8 0 19 = 129203035887108131700296545 / 154618822656 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus8, swap_G8, projected_G_zero, projected_G_one, genus8_row_12,
    genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18,
    genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_3 :
    Y P 8 0 20 = 14294043381151796606268925 / 12884901888 * ρ ^ 3 ∧
    Y P 8 0 21 = 4822380889196713514797125 / 4294967296 * ρ ^ 2 ∧
    Y P 8 0 22 = 1654168806997277235039375 / 2147483648 * ρ ^ 1 ∧
    Y P 8 0 23 = 577035630347887407571875 / 2147483648 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus8, projected_G_zero, projected_G_one, genus8_row_22, genus8_row_23, genus8_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_4 :
    Y P 8 1 1 = 375424486126642864970723971272458377219637 /
      2001591240039062439584713408512000000 * ρ ^ 21 ∧
    Y P 8 1 2 = 78146938350318038079485398840940512327547 / 51322852308693908707300343808000000
      * ρ ^ 20 ∧
    Y P 8 1 3 = 41894826414339351242928906240022576810481 / 4205023613527442099967885312000000 *
      ρ ^ 19 ∧
    Y P 8 1 4 = 121805228298694925323064398158693462121 / 2107781259913504812013977600000 * ρ ^
      18 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus8, swap_G8, projected_G_one,
    genus8_row_4, genus8_row_5, genus8_row_6, genus8_row_7, genus8_row_8, genus8_row_9,
    genus8_row_10, genus8_row_11, genus8_row_12, genus8_row_13, genus8_row_14, genus8_row_15,
    genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21,
    genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
