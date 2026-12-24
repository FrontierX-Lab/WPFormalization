import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Rows3

/-! Genus 7. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus7_row_19 :
    Progression.G P 7 2 17 = 773 / 10952 * Progression.W P 7 18 ∧
    Progression.G P 7 3 16 = 1541 / 16428 * Progression.W P 7 18 ∧
    Progression.G P 7 4 15 = 15175 / 180708 * Progression.W P 7 18 ∧
    Progression.G P 7 5 14 = 970829 / 11203896 * Progression.W P 7 18 ∧
    Progression.G P 7 6 13 = 7069819 / 81228246 * Progression.W P 7 18 ∧
    Progression.G P 7 7 12 = 7016909 / 81228246 * Progression.W P 7 18 ∧
    Progression.G P 7 8 11 = 84642061 / 974738952 * Progression.W P 7 18 ∧
    Progression.G P 7 9 10 = 971513047 / 11209497948 * Progression.W P 7 18 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 17 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 16 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 15 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 14 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 13 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 12 (by decide) (by decide)
  have h8 := projected_G_second P (g := 7) (by decide) 8 11 (by decide) (by decide)
  have h9 := projected_G_second P (g := 7) (by decide) 9 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9) / 48

theorem genus7_row_20 :
    Progression.G P 7 2 18 = 1 / 13 * Progression.W P 7 19 ∧
    Progression.G P 7 3 17 = 99 / 962 * Progression.W P 7 19 ∧
    Progression.G P 7 4 16 = 87 / 962 * Progression.W P 7 19 ∧
    Progression.G P 7 5 15 = 993 / 10582 * Progression.W P 7 19 ∧
    Progression.G P 7 6 14 = 420 / 4433 * Progression.W P 7 19 ∧
    Progression.G P 7 7 13 = 444225 / 4756609 * Progression.W P 7 19 ∧
    Progression.G P 7 8 12 = 447800 / 4756609 * Progression.W P 7 19 ∧
    Progression.G P 7 9 11 = 2689231 / 28539654 * Progression.W P 7 19 ∧
    Progression.G P 7 10 10 = 20494267 / 218804014 * Progression.W P 7 19 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 18 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 17 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 16 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 15 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 14 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 13 (by decide) (by decide)
  have h8 := projected_G_second P (g := 7) (by decide) 8 12 (by decide) (by decide)
  have h9 := projected_G_second P (g := 7) (by decide) 9 11 (by decide) (by decide)
  have h10 := projected_G_second P (g := 7) (by decide) 10 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      1 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      2 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      3 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      4 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 5 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 6 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 7 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 8 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 9 * h10) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
