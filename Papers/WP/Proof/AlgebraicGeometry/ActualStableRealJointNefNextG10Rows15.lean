import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows14

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_29 :
    Progression.G P 10 2 27 = 1 / 19 * Progression.W P 10 28 ∧
    Progression.G P 10 3 26 = 15 / 209 * Progression.W P 10 28 ∧
    Progression.G P 10 4 25 = 732 / 11077 * Progression.W P 10 28 ∧
    Progression.G P 10 5 24 = 12633 / 188309 * Progression.W P 10 28 ∧
    Progression.G P 10 6 23 = 177753 / 2636326 * Progression.W P 10 28 ∧
    Progression.G P 10 7 22 = 8323503 / 123907322 * Progression.W P 10 28 ∧
    Progression.G P 10 8 21 = 438621 / 6521438 * Progression.W P 10 28 ∧
    Progression.G P 10 9 20 = 358470045 / 5328014846 * Progression.W P 10 28 ∧
    Progression.G P 10 10 19 = 14689512093 / 218448608686 * Progression.W P 10 28 ∧
    Progression.G P 10 11 18 = 14693690421 / 218448608686 * Progression.W P 10 28 ∧
    Progression.G P 10 12 17 = 543690570963 / 8082598521382 * Progression.W P 10 28 ∧
    Progression.G P 10 13 16 = 543587605023 / 8082598521382 * Progression.W P 10 28 ∧
    Progression.G P 10 14 15 = 543671849883 / 8082598521382 * Progression.W P 10 28 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 27 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 26 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 25 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 24 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 23 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 22 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 21 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 20 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 19 (by decide) (by decide)
  have h11 := projected_G_second P (g := 10) (by decide) 11 18 (by decide) (by decide)
  have h12 := projected_G_second P (g := 10) (by decide) 12 17 (by decide) (by decide)
  have h13 := projected_G_second P (g := 10) (by decide) 13 16 (by decide) (by decide)
  have h14 := projected_G_second P (g := 10) (by decide) 14 15 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10 + 2 * h11 + 2 * h12 + 2 * h13 + 2 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 4 * h11 + 4 * h12 + 4 * h13 + 4 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 6 * h11 + 6 * h12 + 6 * h13 + 6 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 8 * h11 + 8 * h12 + 8 * h13 + 8 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 10 * h11 + 10 * h12 + 10 * h13 + 10 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 12 * h11 + 12 * h12 + 12 * h13 + 12 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 14 * h11 + 14 * h12 + 14 * h13 + 14 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 16 * h11 + 16 * h12 + 16 * h13 + 16 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 18 * h11 + 18 * h12 + 18 * h13 + 18 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 20 * h12 + 20 * h13 + 20 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 22 * h12 + 22 * h13 + 22 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 22 * h12 + 24 * h13 + 24 * h14) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 22 * h12 + 24 * h13 + 26 * h14) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
