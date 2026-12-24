import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows6

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_23 :
    Progression.G P 9 2 21 = 43838087 / 894328780 * Progression.W P 9 22 ∧
    Progression.G P 9 3 20 = 633272104 / 9614034385 * Progression.W P 9 22 ∧
    Progression.G P 9 4 19 = 562973223 / 9166869995 * Progression.W P 9 22 ∧
    Progression.G P 9 5 18 = 319102534867 / 5124280327205 * Progression.W P 9 22 ∧
    Progression.G P 9 6 17 = 11837115870659 / 189598372106585 * Progression.W P 9 22 ∧
    Progression.G P 9 7 16 = 166405222683 / 2670399607135 * Progression.W P 9 22 ∧
    Progression.G P 9 8 15 = 11824825722568 / 189598372106585 * Progression.W P 9 22 ∧
    Progression.G P 9 9 14 = 733112305759051 / 11755099070608270 * Progression.W P 9 22 ∧
    Progression.G P 9 10 13 = 366526541919933 / 5877549535304135 * Progression.W P 9 22 ∧
    Progression.G P 9 11 12 = 10630120854069797 / 170448936523819915 * Progression.W P 9 22 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 21 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 20 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 19 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 18 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 17 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 16 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 15 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 14 (by decide) (by decide)
  have h10 := projected_G_second P (g := 9) (by decide) 10 13 (by decide) (by decide)
  have h11 := projected_G_second P (g := 9) (by decide) 11 12 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [genus9_scale]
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

theorem genus9_row_24 :
    Progression.G P 9 2 22 = 4401784 / 84583691 * Progression.W P 9 23 ∧
    Progression.G P 9 3 21 = 11858971 / 169167382 * Progression.W P 9 23 ∧
    Progression.G P 9 4 20 = 472169997 / 7274197426 * Progression.W P 9 23 ∧
    Progression.G P 9 5 19 = 19664364757 / 298242094466 * Progression.W P 9 23 ∧
    Progression.G P 9 6 18 = 256471648529 / 3877147228058 * Progression.W P 9 23 ∧
    Progression.G P 9 7 17 = 9464382127749 / 143454447438146 * Progression.W P 9 23 ∧
    Progression.G P 9 8 16 = 9475582189765 / 143454447438146 * Progression.W P 9 23 ∧
    Progression.G P 9 9 15 = 9475081226081 / 143454447438146 * Progression.W P 9 23 ∧
    Progression.G P 9 10 14 = 293682891884709 / 4447087870582526 * Progression.W P 9 23 ∧
    Progression.G P 9 11 13 = 181235779413823 / 2743947835040282 * Progression.W P 9 23 ∧
    Progression.G P 9 12 12 = 293706269313329 / 4447087870582526 * Progression.W P 9 23 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 22 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 21 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 20 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 19 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 18 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 17 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 16 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 15 (by decide) (by decide)
  have h10 := projected_G_second P (g := 9) (by decide) 10 14 (by decide) (by decide)
  have h11 := projected_G_second P (g := 9) (by decide) 11 13 (by decide) (by decide)
  have h12 := projected_G_second P (g := 9) (by decide) 12 12 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10 + 2 * h11 + 1 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 4 * h11 + 2 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 6 * h11 + 3 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 8 * h11 + 4 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 10 * h11 + 5 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 12 * h11 + 6 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 14 * h11 + 7 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 16 * h11 + 8 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 18 * h11 + 9 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 10 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 11 * h12) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
