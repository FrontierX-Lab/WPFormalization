import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows2

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_16 :
    Progression.G P 8 2 14 = 21659755638889151823 / 524326880973769991842 * Progression.W P 8 15 ∧
    Progression.G P 8 3 13 = 13457927233682794076 / 245249670132892415539 * Progression.W P 8 15 ∧
    Progression.G P 8 4 12 = 1189259204988744687410 / 22808219322358994645127 * Progression.W P
      8 15 ∧
    Progression.G P 8 5 11 = 24017818993500370170461 / 456164386447179892902540 * Progression.W
      P 8 15 ∧
    Progression.G P 8 6 10 = 276549613605644823353717 / 5245890444142568768379210 *
      Progression.W P 8 15 ∧
    Progression.G P 8 7 9 = 184266280049108880687841 / 3497260296095045845586140 * Progression.W
      P 8 15 ∧
    Progression.G P 8 8 8 = 5253198941960205842403563 / 99671918438708806599204990 *
      Progression.W P 8 15 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 14 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 13 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 12 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 11 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 10 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 9 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 3 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 5 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 7 * h8) / 48

theorem genus8_row_17 :
    Progression.G P 8 2 15 = 34614236024095553 / 784877848868209602 * Progression.W P 8 16 ∧
    Progression.G P 8 3 14 = 475348263523152021 / 8110404438304832554 * Progression.W P 8 16 ∧
    Progression.G P 8 4 13 = 19546772767787991568 / 352802593066260216099 * Progression.W P 8 16 ∧
    Progression.G P 8 5 12 = 5390821778175250421 / 96218889018070968027 * Progression.W P 8 16 ∧
    Progression.G P 8 6 11 = 107971401663618372617 / 1924377780361419360540 * Progression.W P 8
      16 ∧
    Progression.G P 8 7 10 = 2481411921973271744687 / 44260688948312645292420 * Progression.W P
      8 16 ∧
    Progression.G P 8 8 9 = 20019713762488402682 / 356941039905747139455 * Progression.W P 8 16
      := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 15 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 14 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 13 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 12 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 11 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 10 (by decide) (by decide)
  have h8 := projected_G_second P (g := 8) (by decide) 8 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
