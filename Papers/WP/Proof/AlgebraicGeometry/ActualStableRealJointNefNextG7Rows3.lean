import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Rows2

/-! Genus 7. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus7_row_16 :
    Progression.G P 7 2 14 = 993408662957 / 18027840167138 * Progression.W P 7 15 ∧
    Progression.G P 7 3 13 = 19002441397629 / 261403682423501 * Progression.W P 7 15 ∧
    Progression.G P 7 4 12 = 17657203270564 / 261403682423501 * Progression.W P 7 15 ∧
    Progression.G P 7 5 11 = 539228640062491 / 7842110472705030 * Progression.W P 7 15 ∧
    Progression.G P 7 6 10 = 414069488463996 / 6012284695740523 * Progression.W P 7 15 ∧
    Progression.G P 7 7 9 = 6201122784185227 / 90184270436107845 * Progression.W P 7 15 ∧
    Progression.G P 7 8 8 = 78635426608748147 / 1142334092190699370 * Progression.W P 7 15 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 14 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 13 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 12 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 11 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 10 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 9 (by decide) (by decide)
  have h8 := projected_G_second P (g := 7) (by decide) 8 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 3 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 5 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 7 * h8) / 48

theorem genus7_row_17 :
    Progression.G P 7 2 15 = 6925771 / 115928956 * Progression.W P 7 16 ∧
    Progression.G P 7 3 14 = 850734553 / 10781392908 * Progression.W P 7 16 ∧
    Progression.G P 7 4 13 = 183028268 / 2521454793 * Progression.W P 7 16 ∧
    Progression.G P 7 5 12 = 175644576 / 2368639351 * Progression.W P 7 16 ∧
    Progression.G P 7 6 11 = 15840597691 / 213177541590 * Progression.W P 7 16 ∧
    Progression.G P 7 7 10 = 36338083856 / 490308345657 * Progression.W P 7 16 ∧
    Progression.G P 7 8 9 = 145580427743 / 1961233382628 * Progression.W P 7 16 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 15 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 14 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 13 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 12 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 11 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 10 (by decide) (by decide)
  have h8 := projected_G_second P (g := 7) (by decide) 8 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8) / 48

theorem genus7_row_18 :
    Progression.G P 7 2 16 = 259888 / 4005925 * Progression.W P 7 17 ∧
    Progression.G P 7 3 15 = 7568881 / 88130350 * Progression.W P 7 17 ∧
    Progression.G P 7 4 14 = 9692593 / 124183675 * Progression.W P 7 17 ∧
    Progression.G P 7 5 13 = 3172844287 / 39614592325 * Progression.W P 7 17 ∧
    Progression.G P 7 6 12 = 3181343932 / 39614592325 * Progression.W P 7 17 ∧
    Progression.G P 7 7 11 = 15843418422 / 198072961625 * Progression.W P 7 17 ∧
    Progression.G P 7 8 10 = 37784803862 / 471277046625 * Progression.W P 7 17 ∧
    Progression.G P 7 9 9 = 730140143967 / 9111356234750 * Progression.W P 7 17 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 16 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 15 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 14 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 13 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 12 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 11 (by decide) (by decide)
  have h8 := projected_G_second P (g := 7) (by decide) 8 10 (by decide) (by decide)
  have h9 := projected_G_second P (g := 7) (by decide) 9 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 2 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 3 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 4 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 5 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 6 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 7 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 8 *
      h9) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
