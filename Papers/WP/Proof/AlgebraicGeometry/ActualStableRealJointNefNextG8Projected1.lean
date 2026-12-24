import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Projected0

/-! Genus 8. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_Y_6 :
    Y P 7 2 2 = 2679758632970037147826475183573 / 9382929397763109027840000 * ρ ^ 16 ∧
    Y P 7 2 3 = 6709146939992535514297635047849 / 4105031611521360199680000 * ρ ^ 15 ∧
    Y P 7 2 4 = 96037427083995523457980943611 / 11308627028984463360000 * ρ ^ 14 ∧
    Y P 7 2 5 = 72322374229578063928304121569 / 1777069961697558528000 * ρ ^ 13 ∧
    Y P 7 2 6 = 4938056064218041679295002431 / 27339537872270131200 * ρ ^ 12 ∧
    Y P 7 2 7 = 4398115173127795326119053573 / 5923566538991861760 * ρ ^ 11 ∧
    Y P 7 2 8 = 183486074503743723234515543 / 65094137791119360 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus7, swap_G7, genus7_row_4, genus7_row_5, genus7_row_6,
    genus7_row_7, genus7_row_8, genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12,
    genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18,
    genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_7 :
    Y P 7 2 9 = 533202615832678167623612719 / 54245114825932800 * ρ ^ 9 ∧
    Y P 7 2 10 = 1140956825293328908608683 / 36528696852480 * ρ ^ 8 ∧
    Y P 7 2 11 = 136169236299158756403433 / 1522029035520 * ρ ^ 7 ∧
    Y P 7 2 12 = 9899917929007560755455 / 43486543872 * ρ ^ 6 ∧
    Y P 7 2 13 = 3657227486303818098235 / 7247757312 * ρ ^ 5 ∧
    Y P 7 2 14 = 6870043373037598141505 / 7247757312 * ρ ^ 4 ∧
    Y P 7 2 15 = 291825842171525436775 / 201326592 * ρ ^ 3 ∧
    Y P 7 2 16 = 113579143250132234675 / 67108864 * ρ ^ 2 ∧
    Y P 7 2 17 = 45019056939299568125 / 33554432 * ρ ^ 1 ∧
    Y P 7 2 18 = 18177561857350520625 / 33554432 ∧
    Y P 7 3 3 = 1470492806485933353237422419 / 173091230035476480000 * ρ ^ 14 ∧
    Y P 7 3 4 = 216983967009311349011898489293 / 5331209885092675584000 * ρ ^ 13 ∧
    Y P 7 3 5 = 440960627652063078195924647 / 2441030167166976000 * ρ ^ 12 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus7, swap_G7, genus7_row_6, genus7_row_7, genus7_row_8,
    genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14,
    genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20,
    genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_8 :
    Y P 7 3 6 = 80565795473001709497993241 / 108490229651865600 * ρ ^ 11 ∧
    Y P 7 3 7 = 38234055313821142885798663 / 13561278706483200 * ρ ^ 10 ∧
    Y P 7 3 8 = 115740029741409301592351 / 11771943321600 * ρ ^ 9 ∧
    Y P 7 3 9 = 244558683343978479377639 / 7827577896960 * ρ ^ 8 ∧
    Y P 7 3 10 = 58377123483302874463499 / 652298158080 * ρ ^ 7 ∧
    Y P 7 3 11 = 2475916325462231551625 / 10871635968 * ρ ^ 6 ∧
    Y P 7 3 12 = 135513243294726685245 / 268435456 * ρ ^ 5 ∧
    Y P 7 3 13 = 286403693092333739195 / 301989888 * ρ ^ 4 ∧
    Y P 7 3 14 = 3041801282786090825 / 2097152 * ρ ^ 3 ∧
    Y P 7 3 15 = 28417230829467555075 / 16777216 * ρ ^ 2 ∧
    Y P 7 3 16 = 22532146261089840375 / 16777216 * ρ ^ 1 ∧
    Y P 7 3 17 = 9100845895659643125 / 16777216 ∧
    Y P 7 4 4 = 28579147763220079349953073 / 158214918242304000 * ρ ^ 12 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus7, swap_G7, genus7_row_8, genus7_row_9, genus7_row_10, genus7_row_11,
    genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17,
    genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_9 :
    Y P 7 4 5 = 13427318501408437140816563 / 18081704941977600 * ρ ^ 11 ∧
    Y P 7 4 6 = 171641616771356443725233 / 60881161420800 * ρ ^ 10 ∧
    Y P 7 4 7 = 1097347443033155592501043 / 111615462604800 * ρ ^ 9 ∧
    Y P 7 4 8 = 81515781491577832865249 / 2609192632320 * ρ ^ 8 ∧
    Y P 7 4 9 = 135123762411225494071 / 1509949440 * ρ ^ 7 ∧
    Y P 7 4 10 = 5730802540399705609 / 25165824 * ρ ^ 6 ∧
    Y P 7 4 11 = 304869921241442185603 / 603979776 * ρ ^ 5 ∧
    Y P 7 4 12 = 95452949488565797765 / 100663296 * ρ ^ 4 ∧
    Y P 7 4 13 = 48658290518618255475 / 33554432 * ρ ^ 3 ∧
    Y P 7 4 14 = 56817184909262552775 / 33554432 * ρ ^ 2 ∧
    Y P 7 4 15 = 22522283698987697625 / 16777216 * ρ ^ 1 ∧
    Y P 7 4 16 = 9095054711507139375 / 16777216 ∧
    Y P 7 5 5 = 4634331711572388837938863 / 1643791358361600 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus7, swap_G7, genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12,
    genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18,
    genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
