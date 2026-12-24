import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Rows1

/-! Genus 6. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus6_row_14 :
    Progression.G P 6 2 12 = 611879 / 9202516 * Progression.W P 6 13 ∧
    Progression.G P 6 3 11 = 95743139 / 1104301920 * Progression.W P 6 13 ∧
    Progression.G P 6 4 10 = 335401209 / 4233157360 * Progression.W P 6 13 ∧
    Progression.G P 6 5 9 = 2065729703 / 25398944160 * Progression.W P 6 13 ∧
    Progression.G P 6 6 8 = 9825803369 / 120644984760 * Progression.W P 6 13 ∧
    Progression.G P 6 7 7 = 33267867559 / 410192948184 * Progression.W P 6 13 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 6) (by decide) 7 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

theorem genus6_row_15 :
    Progression.G P 6 2 13 = 413824 / 5623013 * Progression.W P 6 14 ∧
    Progression.G P 6 3 12 = 540319 / 5623013 * Progression.W P 6 14 ∧
    Progression.G P 6 4 11 = 29138401 / 337380780 * Progression.W P 6 14 ∧
    Progression.G P 6 5 10 = 6026413 / 67476156 * Progression.W P 6 14 ∧
    Progression.G P 6 6 9 = 23124139 / 258658598 * Progression.W P 6 14 ∧
    Progression.G P 6 7 8 = 6567496183 / 73717700430 * Progression.W P 6 14 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 13 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 12 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 11 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 10 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 9 (by decide) (by decide)
  have h7 := projected_G_second P (g := 6) (by decide) 7 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7) / 48

theorem genus6_row_16 :
    Progression.G P 6 2 14 = 157 / 1922 * Progression.W P 6 15 ∧
    Progression.G P 6 3 13 = 2984 / 27869 * Progression.W P 6 15 ∧
    Progression.G P 6 4 12 = 7867 / 83607 * Progression.W P 6 15 ∧
    Progression.G P 6 5 11 = 54843 / 557380 * Progression.W P 6 15 ∧
    Progression.G P 6 6 10 = 947447 / 9614805 * Progression.W P 6 15 ∧
    Progression.G P 6 7 9 = 938581 / 9614805 * Progression.W P 6 15 ∧
    Progression.G P 6 8 8 = 41212 / 418035 * Progression.W P 6 15 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 14 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 13 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 12 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 11 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 10 (by decide) (by decide)
  have h7 := projected_G_second P (g := 6) (by decide) 7 9 (by decide) (by decide)
  have h8 := projected_G_second P (g := 6) (by decide) 8 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 3 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 5 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 7 * h8) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
