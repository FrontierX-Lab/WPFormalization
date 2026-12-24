import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Projected1

/-! Genus 8. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_Y_10 :
    Y P 7 5 6 = 384788951419355828068039 / 39137889484800 * ρ ^ 9 ∧
    Y P 7 5 7 = 81516714053821840394017 / 2609192632320 * ρ ^ 8 ∧
    Y P 7 5 8 = 29187269353157667231067 / 326149079040 * ρ ^ 7 ∧
    Y P 7 5 9 = 1650511611066590103983 / 7247757312 * ρ ^ 6 ∧
    Y P 7 5 10 = 609760029701350569535 / 1207959552 * ρ ^ 5 ∧
    Y P 7 5 11 = 1145488361644497185315 / 1207959552 * ρ ^ 4 ∧
    Y P 7 5 12 = 145984213088277238675 / 100663296 * ρ ^ 3 ∧
    Y P 7 5 13 = 56822372671820280525 / 33554432 * ρ ^ 2 ∧
    Y P 7 5 14 = 22525252317726283125 / 16777216 * ρ ^ 1 ∧
    Y P 7 5 15 = 9096634125366913125 / 16777216 ∧
    Y P 7 6 6 = 634021619126129290139063 / 20293720473600 * ρ ^ 8 ∧
    Y P 7 6 7 = 14593615750742625466471 / 163074539520 * ρ ^ 7 ∧
    Y P 7 6 8 = 45847628078171556317 / 201326592 * ρ ^ 6 ∧
    Y P 7 6 9 = 2032536472874212056349 / 4026531840 * ρ ^ 5 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus7, swap_G7, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14,
    genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20,
    genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_11 :
    Y P 7 6 10 = 2290978971121295958503 / 2415919104 * ρ ^ 4 ∧
    Y P 7 6 11 = 145984543187880299903 / 100663296 * ρ ^ 3 ∧
    Y P 7 6 12 = 56822494636692309525 / 33554432 * ρ ^ 2 ∧
    Y P 7 6 13 = 45050900806559773125 / 33554432 * ρ ^ 1 ∧
    Y P 7 6 14 = 18194108906497899375 / 33554432 ∧
    Y P 7 7 7 = 366779646785310415957 / 1610612736 * ρ ^ 6 ∧
    Y P 7 7 8 = 3658564997394897270499 / 7247757312 * ρ ^ 5 ∧
    Y P 7 7 9 = 254552744149311865543 / 268435456 * ρ ^ 4 ∧
    Y P 7 7 10 = 97322510606893727155 / 67108864 * ρ ^ 3 ∧
    Y P 7 7 11 = 113644067462309218835 / 67108864 * ρ ^ 2 ∧
    Y P 7 7 12 = 45049756312250064375 / 33554432 * ρ ^ 1 ∧
    Y P 7 7 13 = 18192852754206755625 / 33554432 ∧
    Y P 7 8 8 = 6872946361170422575471 / 7247757312 * ρ ^ 4 ∧
    Y P 7 8 9 = 291968738035731741985 / 201326592 * ρ ^ 3 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus7, swap_G7, genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17,
    genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_12 :
    Y P 7 8 10 = 113644671855635105185 / 67108864 * ρ ^ 2 ∧
    Y P 7 8 11 = 45050735180553977875 / 33554432 * ρ ^ 1 ∧
    Y P 7 8 12 = 18193550616590724375 / 33554432 ∧
    Y P 7 9 9 = 14205569487656091545 / 8388608 * ρ ^ 2 ∧
    Y P 7 9 10 = 33787656102001676875 / 25165824 * ρ ^ 1 ∧
    Y P 7 9 11 = 4548407426915226875 / 8388608 ∧
    Y P 7 10 10 = 4548276754712315625 / 8388608 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus7, swap_G7, genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
