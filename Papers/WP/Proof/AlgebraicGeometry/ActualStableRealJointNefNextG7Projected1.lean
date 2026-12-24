import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Projected0

/-! Genus 7. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_Y_5 :
    Y P 6 2 12 = 183617137506978175 / 75497472 * ρ ^ 3 ∧
    Y P 6 2 13 = 28253804183429825 / 8388608 * ρ ^ 2 ∧
    Y P 6 2 14 = 13312552974095375 / 4194304 * ρ ^ 1 ∧
    Y P 6 2 15 = 6405400653526875 / 4194304 ∧
    Y P 6 3 3 = 56278037102581336675361 / 176296623184281600 * ρ ^ 11 ∧
    Y P 6 3 4 = 1281635945969661949637 / 880602513408000 * ρ ^ 10 ∧
    Y P 6 3 5 = 1241735440696899461189 / 205473919795200 * ρ ^ 9 ∧
    Y P 6 3 6 = 1558159788583009493111 / 68491306598400 * ρ ^ 8 ∧
    Y P 6 3 7 = 18834926671653671641 / 244611809280 * ρ ^ 7 ∧
    Y P 6 3 8 = 1257391196083552331 / 5435817984 * ρ ^ 6 ∧
    Y P 6 3 9 = 914173841175175909 / 1509949440 * ρ ^ 5 ∧
    Y P 6 3 10 = 135323596589288107 / 100663296 * ρ ^ 4 ∧
    Y P 6 3 11 = 183746953418669641 / 75497472 * ρ ^ 3 ∧
    Y P 6 3 12 = 28279238629717075 / 8388608 * ρ ^ 2 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus6, swap_G6, genus6_row_6, genus6_row_7, genus6_row_8, genus6_row_9,
    genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15,
    genus6_row_16, genus6_row_17, genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_6 :
    Y P 6 3 13 = 13328690025025375 / 4194304 * ρ ^ 1 ∧
    Y P 6 3 14 = 6416722616679375 / 4194304 ∧
    Y P 6 4 4 = 137955322170777209663 / 22830435532800 * ρ ^ 9 ∧
    Y P 6 4 5 = 519363275662560454639 / 22830435532800 * ρ ^ 8 ∧
    Y P 6 4 6 = 14648641015024497839 / 190253629440 * ρ ^ 7 ∧
    Y P 6 4 7 = 698488637340299519 / 3019898880 * ρ ^ 6 ∧
    Y P 6 4 8 = 2742192084448410769 / 4529848320 * ρ ^ 5 ∧
    Y P 6 4 9 = 135299341310850145 / 100663296 * ρ ^ 4 ∧
    Y P 6 4 10 = 20410861491093073 / 8388608 * ρ ^ 3 ∧
    Y P 6 4 11 = 28267841707360255 / 8388608 * ρ ^ 2 ∧
    Y P 6 4 12 = 13320035880776625 / 4194304 * ρ ^ 1 ∧
    Y P 6 4 13 = 6409890397535625 / 4194304 ∧
    Y P 6 5 5 = 131839394903781931853 / 1712282664960 * ρ ^ 7 ∧
    Y P 6 5 6 = 18859870857083604743 / 81537269760 * ρ ^ 6 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus6, swap_G6, genus6_row_8, genus6_row_9, genus6_row_10, genus6_row_11,
    genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17,
    genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_7 :
    Y P 6 5 7 = 8226851378883859549 / 13589544960 * ρ ^ 5 ∧
    Y P 6 5 8 = 3653316344304853369 / 2717908992 * ρ ^ 4 ∧
    Y P 6 5 9 = 183714666288832679 / 75497472 * ρ ^ 3 ∧
    Y P 6 5 10 = 84815524049230975 / 25165824 * ρ ^ 2 ∧
    Y P 6 5 11 = 39969964257147925 / 12582912 * ρ ^ 1 ∧
    Y P 6 5 12 = 6412167803916875 / 4194304 ∧
    Y P 6 6 6 = 1028368753734010039 / 1698693120 * ρ ^ 5 ∧
    Y P 6 6 7 = 1826636991422557171 / 1358954496 * ρ ^ 4 ∧
    Y P 6 6 8 = 91857637425214661 / 37748736 * ρ ^ 3 ∧
    Y P 6 6 9 = 42407466964087225 / 12582912 * ρ ^ 2 ∧
    Y P 6 6 10 = 19984574769884725 / 6291456 * ρ ^ 1 ∧
    Y P 6 6 11 = 3206334416660375 / 2097152 ∧
    Y P 6 7 7 = 30618542361041635 / 12582912 * ρ ^ 3 ∧
    Y P 6 7 8 = 14135839728505495 / 4194304 * ρ ^ 2 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus6, swap_G6, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15,
    genus6_row_16, genus6_row_17, genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_8 :
    Y P 6 7 9 = 6661325341395725 / 2097152 * ρ ^ 1 ∧
    Y P 6 7 10 = 3205768035595125 / 2097152 ∧
    Y P 6 8 8 = 19985027874736925 / 6291456 * ρ ^ 1 ∧
    Y P 6 8 9 = 3206172593498875 / 2097152 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus6, swap_G6, genus6_row_16, genus6_row_17, genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
