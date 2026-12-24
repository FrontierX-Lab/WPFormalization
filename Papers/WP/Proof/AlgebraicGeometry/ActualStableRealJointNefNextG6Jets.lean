import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Pairs0

/-! Genus 6. Evaluate the projected derivatives from lower genera. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_input_B :
    projectedB P 5 2 = 21185241498983729441 / 23138931792936960000 * ρ ^ 13 ∧
    projectedB P 5 3 = 4887767271945454483 / 355983566045184000 * ρ ^ 12 ∧
    projectedB P 5 4 = 153993646382699201 / 1412633198592000 * ρ ^ 11 ∧
    projectedB P 5 5 = 131288146729897127 / 192631799808000 * ρ ^ 10 ∧
    projectedB P 5 6 = 24701974641018071 / 6726824755200 * ρ ^ 9 ∧
    projectedB P 5 7 = 74731613961339037 / 4280706662400 * ρ ^ 8 ∧
    projectedB P 5 8 = 112485599449291 / 1528823808 * ρ ^ 7 ∧
    projectedB P 5 9 = 46422228302147 / 169869312 * ρ ^ 6 ∧
    projectedB P 5 10 = 249616538016781 / 283115520 * ρ ^ 5 ∧
    projectedB P 5 11 = 136579264829189 / 56623104 * ρ ^ 4 ∧
    projectedB P 5 12 = 3177653039561 / 589824 * ρ ^ 3 ∧
    projectedB P 5 13 = 1209721087575 / 131072 * ρ ^ 2 ∧
    projectedB P 5 14 = 2830490788125 / 262144 * ρ ^ 1 ∧
    projectedB P 5 15 = 1698294472875 / 262144 := by
  simp only [projectedB_from_Y, Nat.reduceSub, five_Y_0, five_Y_1, and_self]

theorem genus6_input_D :
    projectedD P 5 2 = 3566488823879908291 / 21189497978880000 * ρ ^ 12 ∧
    projectedD P 5 3 = 3256368572646140659 / 2472108097536000 * ρ ^ 11 ∧
    projectedD P 5 4 = 33268718880176449 / 4013162496000 * ρ ^ 10 ∧
    projectedD P 5 5 = 880568777210101703 / 19619905536000 * ρ ^ 9 ∧
    projectedD P 5 6 = 76382409755334083 / 356725555200 * ρ ^ 8 ∧
    projectedD P 5 7 = 2524231089291559 / 2786918400 * ρ ^ 7 ∧
    projectedD P 5 8 = 14589619417 / 4320 * ρ ^ 6 ∧
    projectedD P 5 9 = 774490030182401 / 70778880 * ρ ^ 5 ∧
    projectedD P 5 10 = 709706211685991 / 23592960 * ρ ^ 4 ∧
    projectedD P 5 11 = 13283147676799 / 196608 * ρ ^ 3 ∧
    projectedD P 5 12 = 7634364430693 / 65536 * ρ ^ 2 ∧
    projectedD P 5 13 = 8999008643625 / 65536 * ρ ^ 1 ∧
    projectedD P 5 14 = 5446254688875 / 65536 := by
  simp (disch := decide) only [D_of_projected, rawJetB, low_pair_excess, edge1, edge2,
    genus_three_origin, origin_4, five_Y_2, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd, projectedB_excess, four_input_B,
    five_input_B, genus6_input_B, mul_zero, zero_mul, zero_add, add_zero]
  repeat' constructor
  all_goals ring

theorem genus6_input_C :
    projectedC P 4 2 = 909612310986473 / 370816214630400 * ρ ^ 11 ∧
    projectedC P 4 3 = 3413376833511487 / 144473849856000 * ρ ^ 10 ∧
    projectedC P 4 4 = 3933462606680479 / 24078974976000 * ρ ^ 9 ∧
    projectedC P 4 5 = 495644410908683 / 535088332800 * ρ ^ 8 ∧
    projectedC P 4 6 = 101034648894827 / 22295347200 * ρ ^ 7 ∧
    projectedC P 4 7 = 85993787783123 / 4459069440 * ρ ^ 6 ∧
    projectedC P 4 8 = 2506889882393 / 35389440 * ρ ^ 5 ∧
    projectedC P 4 9 = 23366104250489 / 106168320 * ρ ^ 4 ∧
    projectedC P 4 10 = 109723493737 / 196608 * ρ ^ 3 ∧
    projectedC P 4 11 = 71217387241 / 65536 * ρ ^ 2 ∧
    projectedC P 4 12 = 142370433205 / 98304 * ρ ^ 1 ∧
    projectedC P 4 13 = 32534376875 / 32768 := by
  have he (i : ℕ) (hi : 2 ≤ i) :
      projectedC P 4 i = 4 * (Progression.W P 5 i + Progression.G P 5 (i - 1) 2) -
        ∑ t ∈ Finset.range 6,
          (q P t 0 * projectedB P (5 - t) i + projectedB P t i * q P (5 - t) 0) :=
    C_of_projected P (g := 5) (by decide) hi
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [he, swap_G5, projected_G_one, five_scale, five_bottom, hz,
    five_row_4, five_row_5, five_row_6, five_row_7, five_row_8, five_row_9, five_row_10,
    five_row_11, five_row_12, five_row_13, five_row_14, low_q_one, low_q_two, low_q_three,
    low_q_four, low_q_five, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceSub, projectedB_excess, four_input_B, five_input_B, genus6_input_B, mul_zero,
    zero_mul, zero_add, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
