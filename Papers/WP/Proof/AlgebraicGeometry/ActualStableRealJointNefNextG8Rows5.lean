import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows4

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_20 :
    Progression.G P 8 2 18 = 8185747 / 151770398 * Progression.W P 8 19 ∧
    Progression.G P 8 3 17 = 4847447693 / 67386056712 * Progression.W P 8 19 ∧
    Progression.G P 8 4 16 = 2245189277 / 33693028356 * Progression.W P 8 19 ∧
    Progression.G P 8 5 15 = 50249646827 / 741246623832 * Progression.W P 8 19 ∧
    Progression.G P 8 6 14 = 390399199979 / 5744661334698 * Progression.W P 8 19 ∧
    Progression.G P 8 7 13 = 5648030119661 / 83297589353121 * Progression.W P 8 19 ∧
    Progression.G P 8 8 12 = 16964004563293 / 249892768059363 * Progression.W P 8 19 ∧
    Progression.G P 8 9 11 = 1356994381694929 / 19991421444749040 * Progression.W P 8 19 ∧
    Progression.G P 8 10 10 = 15602846231355619 / 229901346614613960 * Progression.W P 8 19 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 18 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 17 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 16 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 15 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 14 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 13 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 12 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 11 (by decide) (by decide)
  have h10 := projected_G_second P (g := 8) (by decide) 10 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [genus8_scale]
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

theorem genus8_row_21 :
    Progression.G P 8 2 19 = 62646 / 1083671 * Progression.W P 8 20 ∧
    Progression.G P 8 3 18 = 1088888 / 14087723 * Progression.W P 8 20 ∧
    Progression.G P 8 4 17 = 147941909 / 2084983004 * Progression.W P 8 20 ∧
    Progression.G P 8 5 16 = 150918557 / 2084983004 * Progression.W P 8 20 ∧
    Progression.G P 8 6 15 = 37852775 / 521245751 * Progression.W P 8 20 ∧
    Progression.G P 8 7 14 = 28524097 / 394112641 * Progression.W P 8 20 ∧
    Progression.G P 8 8 13 = 33975441823 / 468599930149 * Progression.W P 8 20 ∧
    Progression.G P 8 9 12 = 33966616188 / 468599930149 * Progression.W P 8 20 ∧
    Progression.G P 8 10 11 = 4075777194379 / 56231991617880 * Progression.W P 8 20 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 19 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 18 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 17 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 16 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 15 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 14 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 13 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 12 (by decide) (by decide)
  have h10 := projected_G_second P (g := 8) (by decide) 10 11 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
