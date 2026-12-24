import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveInverse

/-! Restore the first two projected rows from the connected discrepancy. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_Y_0 :
    Y P 4 0 1 = 92480712720869/1011316948992000 * ρ ^ 10 ∧
    Y P 4 0 2 = 231834121677449/168552824832000 * ρ ^ 9 ∧
    Y P 4 0 3 = 5770081176611/535088332800 * ρ ^ 8 ∧
    Y P 4 0 4 = 868957265783/13377208320 * ρ ^ 7 ∧
    Y P 4 0 5 = 292266956761/891813888 * ρ ^ 6 ∧
    Y P 4 0 6 = 347305427131/247726080 * ρ ^ 5 ∧
    Y P 4 0 7 = 534007786169/106168320 * ρ ^ 4 ∧
    Y P 4 0 8 = 8655227867/589824 * ρ ^ 3 ∧
    Y P 4 0 9 = 2151899321/65536 * ρ ^ 2 ∧
    Y P 4 0 10 = 4945225285/98304 * ρ ^ 1 ∧
    Y P 4 0 11 = 1301375075/32768 := by
  simp (disch := decide) only [shifted_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,low_q_four,swap_G4,projected_G_zero,
    projected_G_one,four_row_4,four_row_5,four_row_6,
    four_row_7,four_row_8,four_row_9,four_row_10,
    four_row_11,four_scale,four_bottom,zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem four_Y_1 :
    Y P 4 1 1 = 74706907467169/56184274944000 * ρ ^ 9 ∧
    Y P 4 1 2 = 5656878886469/535088332800 * ρ ^ 8 ∧
    Y P 4 1 3 = 10509376391/165150720 * ρ ^ 7 ∧
    Y P 4 1 4 = 157747370183/495452160 * ρ ^ 6 ∧
    Y P 4 1 5 = 1006026962789/743178240 * ρ ^ 5 ∧
    Y P 4 1 6 = 170634684649/35389440 * ρ ^ 4 ∧
    Y P 4 1 7 = 2742319151/196608 * ρ ^ 3 ∧
    Y P 4 1 8 = 6074628989/196608 * ρ ^ 2 ∧
    Y P 4 1 9 = 1530934405/32768 * ρ ^ 1 ∧
    Y P 4 1 10 = 1188212025/32768 := by
  simp (disch := decide) only [shifted_Y,recoverAt,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    inverse_4,low_q_four,swap_G4,projected_G_one,
    four_row_4,four_row_5,four_row_6,four_row_7,
    four_row_8,four_row_9,four_row_10,four_row_11,
    four_scale,zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
