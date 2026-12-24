import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows5

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_22 :
    Progression.G P 8 2 20 = 803 / 12943 * Progression.W P 8 21 ∧
    Progression.G P 8 3 19 = 44178 / 530663 * Progression.W P 8 21 ∧
    Progression.G P 8 4 18 = 521639 / 6898619 * Progression.W P 8 21 ∧
    Progression.G P 8 5 17 = 19750463 / 255248903 * Progression.W P 8 21 ∧
    Progression.G P 8 6 16 = 19844249 / 255248903 * Progression.W P 8 21 ∧
    Progression.G P 8 7 15 = 19738598 / 255248903 * Progression.W P 8 21 ∧
    Progression.G P 8 8 14 = 613634183 / 7912715993 * Progression.W P 8 21 ∧
    Progression.G P 8 9 13 = 17789474032 / 229468763797 * Progression.W P 8 21 ∧
    Progression.G P 8 10 12 = 1839200849 / 23738147979 * Progression.W P 8 21 ∧
    Progression.G P 8 11 11 = 106771380967 / 1376812582782 * Progression.W P 8 21 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 20 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 19 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 18 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 17 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 16 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 15 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 14 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 13 (by decide) (by decide)
  have h10 := projected_G_second P (g := 8) (by decide) 10 12 (by decide) (by decide)
  have h11 := projected_G_second P (g := 8) (by decide) 11 11 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10 + 1 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 2 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 3 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 4 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 5 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 6 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 7 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 8 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 9 * h11) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 10 * h11) / 48

theorem genus8_row_23 :
    Progression.G P 8 2 21 = 1 / 15 * Progression.W P 8 22 ∧
    Progression.G P 8 3 20 = 58 / 645 * Progression.W P 8 22 ∧
    Progression.G P 8 4 19 = 711 / 8815 * Progression.W P 8 22 ∧
    Progression.G P 8 5 18 = 9488 / 114595 * Progression.W P 8 22 ∧
    Progression.G P 8 6 17 = 353751 / 4240015 * Progression.W P 8 22 ∧
    Progression.G P 8 7 16 = 350748 / 4240015 * Progression.W P 8 22 ∧
    Progression.G P 8 8 15 = 352113 / 4240015 * Progression.W P 8 22 ∧
    Progression.G P 8 9 14 = 10923238 / 131440465 * Progression.W P 8 22 ∧
    Progression.G P 8 10 13 = 316039077 / 3811773485 * Progression.W P 8 22 ∧
    Progression.G P 8 11 12 = 2849495468 / 34305961365 * Progression.W P 8 22 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 21 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 20 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 19 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 18 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 17 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 16 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 15 (by decide) (by decide)
  have h9 := projected_G_second P (g := 8) (by decide) 9 14 (by decide) (by decide)
  have h10 := projected_G_second P (g := 8) (by decide) 10 13 (by decide) (by decide)
  have h11 := projected_G_second P (g := 8) (by decide) 11 12 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [genus8_scale]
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
