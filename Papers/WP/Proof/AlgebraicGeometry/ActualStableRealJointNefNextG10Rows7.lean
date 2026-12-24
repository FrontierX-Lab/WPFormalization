import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows6

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_21 :
    Progression.G P 10 2 19 = 2251924334062944929262300904 / 64653465387779474107999977721 *
      Progression.W P 10 20 ∧
    Progression.G P 10 3 18 = 39316107871426265012786966344 / 840495050041133163403999710373 *
      Progression.W P 10 20 ∧
    Progression.G P 10 4 17 = 1391643277954914275021373211942 / 31098316851521927045947989283801
      * Progression.W P 10 20 ∧
    Progression.G P 10 5 16 = 1401271886300946407097816890111 / 31098316851521927045947989283801
      * Progression.W P 10 20 ∧
    Progression.G P 10 6 15 = 215834769681625700669591848925 / 4784356438695681083991998351354 *
      Progression.W P 10 20 ∧
    Progression.G P 10 7 14 = 6687981361346272562392244012851 /
      148315049599566113603751948891974 * Progression.W P 10 20 ∧
    Progression.G P 10 8 13 = 193986516098324133509269627506343 /
      4301136438387417294508806517867246 * Progression.W P 10 20 ∧
    Progression.G P 10 9 12 = 193987715579707079843162575914787 /
      4301136438387417294508806517867246 * Progression.W P 10 20 ∧
    Progression.G P 10 10 11 = 193987351374747474021136813648093 /
      4301136438387417294508806517867246 * Progression.W P 10 20 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 19 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 18 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 17 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 16 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 15 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 14 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 13 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 12 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 11 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [genus10_scale]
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
