import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows3

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_18 :
    Progression.G P 8 2 16 = 98960513971803 / 2100380597845994 * Progression.W P 8 17 ∧
    Progression.G P 8 3 15 = 1447752575097043 / 23104186576305934 * Progression.W P 8 17 ∧
    Progression.G P 8 4 14 = 42178439386055011 / 716229783865483954 * Progression.W P 8 17 ∧
    Progression.G P 8 5 13 = 56318159314782842 / 944121078731774303 * Progression.W P 8 17 ∧
    Progression.G P 8 6 12 = 56411750932796628 / 944121078731774303 * Progression.W P 8 17 ∧
    Progression.G P 8 7 11 = 3381086621700309367 / 56647264723906458180 * Progression.W P 8 17 ∧
    Progression.G P 8 8 10 = 7780762327636031345 / 130288708864984853814 * Progression.W P 8 17 ∧
    Progression.G P 8 9 9 = 6483768104145599192 / 108573924054154044845 * Progression.W P 8 17
      := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 16 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 15 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 14 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 13 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 12 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 11 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 10 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus8_scale]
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

theorem genus8_row_19 :
    Progression.G P 8 2 17 = 4735378689761 / 93988752056664 * Progression.W P 8 18 ∧
    Progression.G P 8 3 16 = 6305076267053 / 93988752056664 * Progression.W P 8 18 ∧
    Progression.G P 8 4 15 = 21581912144765 / 344625424207768 * Progression.W P 8 18 ∧
    Progression.G P 8 5 14 = 61730882055001 / 971217104585528 * Progression.W P 8 18 ∧
    Progression.G P 8 6 13 = 224218740622417 / 3520662004122539 * Progression.W P 8 18 ∧
    Progression.G P 8 7 12 = 2014844423408434 / 31685958037102851 * Progression.W P 8 18 ∧
    Progression.G P 8 8 11 = 161322266312988587 / 2534876642968228080 * Progression.W P 8 18 ∧
    Progression.G P 8 9 10 = 412214994124007663 / 6478018087585471760 * Progression.W P 8 18 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 17 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 16 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 15 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 14 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 13 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 12 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 11 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus8_scale]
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
