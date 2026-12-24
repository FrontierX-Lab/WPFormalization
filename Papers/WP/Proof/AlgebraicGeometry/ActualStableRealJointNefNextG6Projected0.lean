import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Initial

/-! Genus 6. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem five_Y_0 :
    Y P 5 0 1 = 21185241498983729441 / 23138931792936960000 * ρ ^ 13 ∧
    Y P 5 0 2 = 4887767271945454483 / 355983566045184000 * ρ ^ 12 ∧
    Y P 5 0 3 = 153993646382699201 / 1412633198592000 * ρ ^ 11 ∧
    Y P 5 0 4 = 131288146729897127 / 192631799808000 * ρ ^ 10 ∧
    Y P 5 0 5 = 24701974641018071 / 6726824755200 * ρ ^ 9 ∧
    Y P 5 0 6 = 74731613961339037 / 4280706662400 * ρ ^ 8 ∧
    Y P 5 0 7 = 112485599449291 / 1528823808 * ρ ^ 7 ∧
    Y P 5 0 8 = 46422228302147 / 169869312 * ρ ^ 6 ∧
    Y P 5 0 9 = 249616538016781 / 283115520 * ρ ^ 5 ∧
    Y P 5 0 10 = 136579264829189 / 56623104 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_five, swap_G5, projected_G_zero, projected_G_one, five_row_4, five_row_5,
    five_row_6, five_row_7, five_row_8, five_row_9, five_row_10, five_row_11, five_row_12,
    five_row_13, five_row_14, five_scale, five_bottom, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem five_Y_1 :
    Y P 5 0 11 = 3177653039561 / 589824 * ρ ^ 3 ∧
    Y P 5 0 12 = 1209721087575 / 131072 * ρ ^ 2 ∧
    Y P 5 0 13 = 2830490788125 / 262144 * ρ ^ 1 ∧
    Y P 5 0 14 = 1698294472875 / 262144 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_five, projected_G_zero, projected_G_one, five_row_13, five_row_14, five_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem five_Y_2 :
    Y P 5 1 1 = 881728936440038779 / 65922882600960000 * ρ ^ 12 ∧
    Y P 5 1 2 = 3184951124356828693 / 29665297170432000 * ρ ^ 11 ∧
    Y P 5 1 3 = 86212465775789777 / 128421199872000 * ρ ^ 10 ∧
    Y P 5 1 4 = 847309919989835077 / 235438866432000 * ρ ^ 9 ∧
    Y P 5 1 5 = 3475038995717381 / 203843174400 * ρ ^ 8 ∧
    Y P 5 1 6 = 12766967886229817 / 178362777600 * ρ ^ 7 ∧
    Y P 5 1 7 = 29987104735577 / 113246208 * ρ ^ 6 ∧
    Y P 5 1 8 = 144482429539721 / 169869312 * ρ ^ 5 ∧
    Y P 5 1 9 = 72833935976581 / 31457280 * ρ ^ 4 ∧
    Y P 5 1 10 = 2695701955947 / 524288 * ρ ^ 3 ∧
    Y P 5 1 11 = 13760673115189 / 1572864 * ρ ^ 2 ∧
    Y P 5 1 12 = 2661312028375 / 262144 * ρ ^ 1 ∧
    Y P 5 1 13 = 1581170716125 / 262144 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_five, swap_G5, projected_G_one, five_row_4, five_row_5, five_row_6,
    five_row_7, five_row_8, five_row_9, five_row_10, five_row_11, five_row_12, five_row_13,
    five_row_14, five_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem five_Y_3 :
    Y P 5 2 2 = 51565725193907693 / 77052719923200 * ρ ^ 10 ∧
    Y P 5 2 3 = 101849840874068407 / 28252663971840 * ρ ^ 9 ∧
    Y P 5 2 4 = 1623686371199971 / 95126814720 * ρ ^ 8 ∧
    Y P 5 2 5 = 284224456240891 / 3963617280 * ρ ^ 7 ∧
    Y P 5 2 6 = 1352522650043519 / 5096079360 * ρ ^ 6 ∧
    Y P 5 2 7 = 144891670981421 / 169869312 * ρ ^ 5 ∧
    Y P 5 2 8 = 394690852394137 / 169869312 * ρ ^ 4 ∧
    Y P 5 2 9 = 2707454100351 / 524288 * ρ ^ 3 ∧
    Y P 5 2 10 = 13835277310855 / 1572864 * ρ ^ 2 ∧
    Y P 5 2 11 = 8038073288245 / 786432 * ρ ^ 1 ∧
    Y P 5 2 12 = 1594184466875 / 262144 ∧
    Y P 5 3 3 = 435309664628417 / 25480396800 * ρ ^ 8 ∧
    Y P 5 3 4 = 548212681585759 / 7644119040 * ρ ^ 7 ∧
    Y P 5 3 5 = 42282045429553 / 159252480 * ρ ^ 6 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_five, swap_G5, five_row_4, five_row_5, five_row_6, five_row_7, five_row_8, five_row_9,
    five_row_10, five_row_11, five_row_12, five_row_13, five_row_14, five_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem five_Y_4 :
    Y P 5 3 6 = 72480569679089 / 84934656 * ρ ^ 5 ∧
    Y P 5 3 7 = 24681949321393 / 10616832 * ρ ^ 4 ∧
    Y P 5 3 8 = 3048157004893 / 589824 * ρ ^ 3 ∧
    Y P 5 3 9 = 865534054385 / 98304 * ρ ^ 2 ∧
    Y P 5 3 10 = 2012276671405 / 196608 * ρ ^ 1 ∧
    Y P 5 3 11 = 399522148025 / 65536 ∧
    Y P 5 4 4 = 18787050637817 / 70778880 * ρ ^ 6 ∧
    Y P 5 4 5 = 3019700810861 / 3538944 * ρ ^ 5 ∧
    Y P 5 4 6 = 457001385659 / 196608 * ρ ^ 4 ∧
    Y P 5 4 7 = 677142765299 / 131072 * ρ ^ 3 ∧
    Y P 5 4 8 = 1153487049715 / 131072 * ρ ^ 2 ∧
    Y P 5 4 9 = 670117633185 / 65536 * ρ ^ 1 ∧
    Y P 5 4 10 = 398730006675 / 65536 ∧
    Y P 5 5 5 = 32906609502613 / 14155776 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_five, swap_G5, five_row_8, five_row_9, five_row_10, five_row_11, five_row_12,
    five_row_13, five_row_14, five_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
