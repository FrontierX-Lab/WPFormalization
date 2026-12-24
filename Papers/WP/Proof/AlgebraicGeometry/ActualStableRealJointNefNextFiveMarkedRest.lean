import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveMarked

/-! Restore the remaining projected rows in genus four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_Y_2 :
    Y P 4 2 2 = 848311877993/13377208320 * ρ ^ 7 ∧
    Y P 4 2 3 = 203477405027/637009920 * ρ ^ 6 ∧
    Y P 4 2 4 = 1008433777471/743178240 * ρ ^ 5 ∧
    Y P 4 2 5 = 102787412101/21233664 * ρ ^ 4 ∧
    Y P 4 2 6 = 8271241979/589824 * ρ ^ 3 ∧
    Y P 4 2 7 = 6118192795/196608 * ρ ^ 2 ∧
    Y P 4 2 8 = 4639940305/98304 * ρ ^ 1 ∧
    Y P 4 2 9 = 1204378175/32768 := by
  simp (disch := decide) only [shifted_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,low_q_four,swap_G4,four_row_4,
    four_row_5,four_row_6,four_row_7,four_row_8,
    four_row_9,four_row_10,four_row_11,four_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem four_Y_3 :
    Y P 4 3 3 = 16035455083/11796480 * ρ ^ 5 ∧
    Y P 4 3 4 = 171311360933/35389440 * ρ ^ 4 ∧
    Y P 4 3 5 = 2759195923/196608 * ρ ^ 3 ∧
    Y P 4 3 6 = 2041370331/65536 * ρ ^ 2 ∧
    Y P 4 3 7 = 1548231685/32768 * ρ ^ 1 ∧
    Y P 4 3 8 = 1208632425/32768 ∧
    Y P 4 4 4 = 918848691/65536 * ρ ^ 3 ∧
    Y P 4 4 5 = 2040590937/65536 * ρ ^ 2 ∧
    Y P 4 4 6 = 1546620075/32768 * ρ ^ 1 ∧
    Y P 4 4 7 = 1203377175/32768 ∧
    Y P 4 5 5 = 1548091545/32768 * ρ ^ 1 ∧
    Y P 4 5 6 = 1206530325/32768 := by
  simp (disch := decide) only [shifted_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,low_q_four,swap_G4,four_row_6,
    four_row_7,four_row_8,four_row_9,four_row_10,
    four_row_11,four_scale,zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
