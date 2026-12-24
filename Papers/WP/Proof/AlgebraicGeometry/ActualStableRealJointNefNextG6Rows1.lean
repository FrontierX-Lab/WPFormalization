import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Rows0

/-! Genus 6. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus6_row_10 :
    Progression.G P 6 2 8 = 52751428463378433 / 1176882668370152662 * Progression.W P 6 9 ∧
    Progression.G P 6 3 7 = 586557422958793154 / 10003502681146297627 * Progression.W P 6 9 ∧
    Progression.G P 6 4 6 = 1117636578938675241 / 20007005362292595254 * Progression.W P 6 9 ∧
    Progression.G P 6 5 5 = 1128156008338538359 / 20007005362292595254 * Progression.W P 6 9 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem genus6_row_11 :
    Progression.G P 6 2 9 = 19335064263445 / 390641412273974 * Progression.W P 6 10 ∧
    Progression.G P 6 3 8 = 2399651217682163 / 37110934166027530 * Progression.W P 6 10 ∧
    Progression.G P 6 4 7 = 3853337837617130 / 63088588082246801 * Progression.W P 6 10 ∧
    Progression.G P 6 5 6 = 19529518484149074 / 315442940411234005 * Progression.W P 6 10 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

theorem genus6_row_12 :
    Progression.G P 6 2 10 = 153634789503761 / 2814818311656214 * Progression.W P 6 11 ∧
    Progression.G P 6 3 9 = 200467655500009 / 2814818311656214 * Progression.W P 6 11 ∧
    Progression.G P 6 4 8 = 3566261326062977 / 53481547921468066 * Progression.W P 6 11 ∧
    Progression.G P 6 5 7 = 30797710807112377 / 454593157332478561 * Progression.W P 6 11 ∧
    Progression.G P 6 6 6 = 61709920280429039 / 909186314664957122 * Progression.W P 6 11 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

theorem genus6_row_13 :
    Progression.G P 6 2 11 = 18477191297 / 306916105456 * Progression.W P 6 12 ∧
    Progression.G P 6 3 10 = 24091368493 / 306916105456 * Progression.W P 6 12 ∧
    Progression.G P 6 4 9 = 111556817661 / 1534580527280 * Progression.W P 6 12 ∧
    Progression.G P 6 5 8 = 49775129761667 / 670611690421360 * Progression.W P 6 12 ∧
    Progression.G P 6 6 7 = 105776517240731 / 1425049842145390 * Progression.W P 6 12 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
