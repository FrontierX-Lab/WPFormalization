import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows8

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_23 :
    Progression.G P 10 2 21 = 8554121591656865549 / 222381869353578979166 * Progression.W P 10
      22 ∧
    Progression.G P 10 3 20 = 494913302857379939959 / 9562420382203896104138 * Progression.W P
      10 22 ∧
    Progression.G P 10 4 19 = 9640060275714027323098 / 196029617835179870134829 * Progression.W
      P 10 22 ∧
    Progression.G P 10 5 18 = 9721409047748526295024 / 196029617835179870134829 * Progression.W
      P 10 22 ∧
    Progression.G P 10 6 17 = 720479573925289301944865 / 14506191719803310389977346 *
      Progression.W P 10 22 ∧
    Progression.G P 10 7 16 = 719972766412926103126049 / 14506191719803310389977346 *
      Progression.W P 10 22 ∧
    Progression.G P 10 8 15 = 720178041297888144316343 / 14506191719803310389977346 *
      Progression.W P 10 22 ∧
    Progression.G P 10 9 14 = 22325615191225609942531097 / 449691943313902622089297726 *
      Progression.W P 10 22 ∧
    Progression.G P 10 10 13 = 647435483467641343401138379 / 13041066356103176040589634054 *
      Progression.W P 10 22 ∧
    Progression.G P 10 11 12 = 647445273618278587640824495 / 13041066356103176040589634054 *
      Progression.W P 10 22 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 21 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 20 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 19 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 18 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 17 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 16 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 15 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 14 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 13 (by decide) (by decide)
  have h11 := projected_G_second P (g := 10) (by decide) 11 12 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10 + 2 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 4 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 6 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 8 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 10 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 12 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 14 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 16 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 18 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
