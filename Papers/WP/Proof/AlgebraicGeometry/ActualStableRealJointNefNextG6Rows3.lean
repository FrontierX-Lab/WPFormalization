import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Rows2

/-! Genus 6. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus6_row_17 :
    Progression.G P 6 2 15 = 1 / 11 * Progression.W P 6 16 ∧
    Progression.G P 6 3 14 = 41 / 341 * Progression.W P 6 16 ∧
    Progression.G P 6 4 13 = 1014 / 9889 * Progression.W P 6 16 ∧
    Progression.G P 6 5 12 = 3217 / 29667 * Progression.W P 6 16 ∧
    Progression.G P 6 6 11 = 6511 / 59334 * Progression.W P 6 16 ∧
    Progression.G P 6 7 10 = 48583 / 454894 * Progression.W P 6 16 ∧
    Progression.G P 6 8 9 = 148609 / 1364682 * Progression.W P 6 16 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 15 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 14 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 13 (by decide) (by decide)
  have h5 := projected_G_second P (g := 6) (by decide) 5 12 (by decide) (by decide)
  have h6 := projected_G_second P (g := 6) (by decide) 6 11 (by decide) (by decide)
  have h7 := projected_G_second P (g := 6) (by decide) 7 10 (by decide) (by decide)
  have h8 := projected_G_second P (g := 6) (by decide) 8 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
