import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Pairs1

/-! Genus 9. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_omega_12 :
    normalized P 8 [4,10] 0 = 630215792235934340344954189 / 13045963161600 * ρ ^ 9 ∧
    normalized P 8 [4,11] 0 = 2559141165992751575521741 / 21743271936 * ρ ^ 8 ∧
    normalized P 8 [4,12] 0 = 10028244695974378107866555 / 38654705664 * ρ ^ 7 ∧
    normalized P 8 [4,13] 0 = 1093631179185311452438095 / 2147483648 * ρ ^ 6 ∧
    normalized P 8 [4,14] 0 = 936426180751884064517625 / 1073741824 * ρ ^ 5 ∧
    normalized P 8 [4,15] 0 = 1360146885349604894247615 / 1073741824 * ρ ^ 4 ∧
    normalized P 8 [4,16] 0 = 50268385458994515137325 / 33554432 * ρ ^ 3 ∧
    normalized P 8 [4,17] 0 = 181519965397816625955375 / 134217728 * ρ ^ 2 ∧
    normalized P 8 [4,18] 0 = 111183574928867429113125 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [4,19] 0 = 554461455533008129981875 / 2147483648 ∧
    normalized P 8 [5,5] 0 = 9888006053717366583691906819 / 15829101969408000 * ρ ^ 13 ∧
    normalized P 8 [5,6] 0 = 323431583937466218083877453203 / 157803970402713600 * ρ ^ 12 ∧
    normalized P 8 [5,7] 0 = 27689236616353988417664453287 / 4383443622297600 * ρ ^ 11 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus8_Y_12, genus8_Y_13, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_13 :
    normalized P 8 [5,8] 0 = 473858033261866016667838759 / 26091926323200 * ρ ^ 10 ∧
    normalized P 8 [5,9] 0 = 2836008032180842260831655841 / 58706834227200 * ρ ^ 9 ∧
    normalized P 8 [5,10] 0 = 12795909400832982407696867 / 108716359680 * ρ ^ 8 ∧
    normalized P 8 [5,11] 0 = 313388782792802885947163 / 1207959552 * ρ ^ 7 ∧
    normalized P 8 [5,12] 0 = 4921459598010183201322195 / 9663676416 * ρ ^ 6 ∧
    normalized P 8 [5,13] 0 = 936454532971871614367205 / 1073741824 * ρ ^ 5 ∧
    normalized P 8 [5,14] 0 = 340049683442287295932455 / 268435456 * ρ ^ 4 ∧
    normalized P 8 [5,15] 0 = 201083257038767086408425 / 134217728 * ρ ^ 3 ∧
    normalized P 8 [5,16] 0 = 181531140066757297191375 / 134217728 * ρ ^ 2 ∧
    normalized P 8 [5,17] 0 = 27798057463395836491875 / 33554432 * ρ ^ 1 ∧
    normalized P 8 [5,18] 0 = 554513952617350576475625 / 2147483648 ∧
    normalized P 8 [6,6] 0 = 36919016024317456337544072551 / 5844591496396800 * ρ ^ 11 ∧
    normalized P 8 [6,7] 0 = 2843150178214217601681811717 / 156551557939200 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus8_Y_13, genus8_Y_14, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_14 :
    normalized P 8 [6,8] 0 = 1890674098826784191799813077 / 39137889484800 * ρ ^ 9 ∧
    normalized P 8 [6,9] 0 = 2456817683636530093634530061 / 20873541058560 * ρ ^ 8 ∧
    normalized P 8 [6,10] 0 = 5014227823878302910535655 / 19327352832 * ρ ^ 7 ∧
    normalized P 8 [6,11] 0 = 273414907962532281906961 / 536870912 * ρ ^ 6 ∧
    normalized P 8 [6,12] 0 = 3745826284082198750619185 / 4294967296 * ρ ^ 5 ∧
    normalized P 8 [6,13] 0 = 2720405359497733466003445 / 2147483648 * ρ ^ 4 ∧
    normalized P 8 [6,14] 0 = 402168218617315142367375 / 268435456 * ρ ^ 3 ∧
    normalized P 8 [6,15] 0 = 726129562112781706254375 / 536870912 * ρ ^ 2 ∧
    normalized P 8 [6,16] 0 = 111193701393476497170375 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [6,17] 0 = 554529559858641574081875 / 2147483648 ∧
    normalized P 8 [7,7] 0 = 84029908951789663368279059 / 1739461754880 * ρ ^ 9 ∧
    normalized P 8 [7,8] 0 = 17061226877463798621556679 / 144955146240 * ρ ^ 8 ∧
    normalized P 8 [7,9] 0 = 5014224242654081986070111 / 19327352832 * ρ ^ 7 ∧
    normalized P 8 [7,10] 0 = 1640487517119572389877609 / 3221225472 * ρ ^ 6 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus8_Y_14, genus8_Y_15, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_15 :
    normalized P 8 [7,11] 0 = 468227425463797739436697 / 536870912 * ρ ^ 5 ∧
    normalized P 8 [7,12] 0 = 8161190588057344347084575 / 6442450944 * ρ ^ 4 ∧
    normalized P 8 [7,13] 0 = 100541527688253859982775 / 67108864 * ρ ^ 3 ∧
    normalized P 8 [7,14] 0 = 363061472263325320109625 / 268435456 * ρ ^ 2 ∧
    normalized P 8 [7,15] 0 = 111191804201548136941875 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [7,16] 0 = 554512168932631605320625 / 2147483648 ∧
    normalized P 8 [8,8] 0 = 208926158142183850662151 / 805306368 * ρ ^ 7 ∧
    normalized P 8 [8,9] 0 = 1230366796722276820518197 / 2415919104 * ρ ^ 6 ∧
    normalized P 8 [8,10] 0 = 468228054104760063583469 / 536870912 * ρ ^ 5 ∧
    normalized P 8 [8,11] 0 = 170025179566617161613827 / 134217728 * ρ ^ 4 ∧
    normalized P 8 [8,12] 0 = 1206502329861359735128925 / 805306368 * ρ ^ 3 ∧
    normalized P 8 [8,13] 0 = 363063492156209479259625 / 268435456 * ρ ^ 2 ∧
    normalized P 8 [8,14] 0 = 55596450348441538160625 / 67108864 * ρ ^ 1 ∧
    normalized P 8 [8,15] 0 = 554520073898999772939375 / 2147483648 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus8_Y_15, zero_add]
  repeat' constructor
  all_goals ring

theorem genus8_omega_16 :
    normalized P 8 [9,9] 0 = 936455941942715683013525 / 1073741824 * ρ ^ 5 ∧
    normalized P 8 [9,10] 0 = 6120903760516060434647729 / 4831838208 * ρ ^ 4 ∧
    normalized P 8 [9,11] 0 = 904876380481314289863815 / 603979776 * ρ ^ 3 ∧
    normalized P 8 [9,12] 0 = 726126138907969771096125 / 536870912 * ρ ^ 2 ∧
    normalized P 8 [9,13] 0 = 111192726301073322530625 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [9,14] 0 = 554521518892852018633125 / 2147483648 ∧
    normalized P 8 [10,10] 0 = 25135445898272250776235 / 16777216 * ρ ^ 3 ∧
    normalized P 8 [10,11] 0 = 90765775034934573799225 / 67108864 * ρ ^ 2 ∧
    normalized P 8 [10,12] 0 = 111192515918826635418125 / 134217728 * ρ ^ 1 ∧
    normalized P 8 [10,13] 0 = 554516785292301558601875 / 2147483648 ∧
    normalized P 8 [11,11] 0 = 13899110510969792233125 / 16777216 * ρ ^ 1 ∧
    normalized P 8 [11,12] 0 = 554520466981618583070625 / 2147483648 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus8_Y_16, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
