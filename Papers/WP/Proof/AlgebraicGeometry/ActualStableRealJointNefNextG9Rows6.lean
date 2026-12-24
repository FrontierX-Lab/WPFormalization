import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows5

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_21 :
    Progression.G P 9 2 19 = 19574664616711871 / 448875540010822672 * Progression.W P 9 20 ∧
    Progression.G P 9 3 18 = 15492631958577979 / 265244637279122488 * Progression.W P 9 20 ∧
    Progression.G P 9 4 17 = 5946548054674887753 / 107954567372602852616 * Progression.W P 9 20 ∧
    Progression.G P 9 5 16 = 6011922879274294633 / 107954567372602852616 * Progression.W P 9 20 ∧
    Progression.G P 9 6 15 = 463270732060567349 / 8304197490200219432 * Progression.W P 9 20 ∧
    Progression.G P 9 7 14 = 652128942828130221 / 11701369190736672836 * Progression.W P 9 20 ∧
    Progression.G P 9 8 13 = 416252471579027373293 / 7465473543689997269368 * Progression.W P 9
      20 ∧
    Progression.G P 9 9 12 = 416245957597156490773 / 7465473543689997269368 * Progression.W P 9
      20 ∧
    Progression.G P 9 10 11 = 260151180595540901971 / 4665920964806248293355 * Progression.W P 9
      20 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 19 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 18 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 17 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 16 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 15 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 14 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 13 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 12 (by decide) (by decide)
  have h10 := projected_G_second P (g := 9) (by decide) 10 11 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [genus9_scale]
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

theorem genus9_row_22 :
    Progression.G P 9 2 20 = 9917712906631 / 214605208229591 * Progression.W P 9 21 ∧
    Progression.G P 9 3 19 = 1090812782932727 / 17597627074826462 * Progression.W P 9 21 ∧
    Progression.G P 9 4 18 = 13301795921146851 / 228769151972744006 * Progression.W P 9 21 ∧
    Progression.G P 9 5 17 = 11587562198535769 / 196847874953291354 * Progression.W P 9 21 ∧
    Progression.G P 9 6 16 = 499310212590196463 / 8464458622991528222 * Progression.W P 9 21 ∧
    Progression.G P 9 7 15 = 498623653291362327 / 8464458622991528222 * Progression.W P 9 21 ∧
    Progression.G P 9 8 14 = 15467044323519607447 / 262398217312737374882 * Progression.W P 9 21 ∧
    Progression.G P 9 9 13 = 14468754653890302613 / 245469300066754318438 * Progression.W P 9 21 ∧
    Progression.G P 9 10 12 = 448514050027447611703 / 7609548302069383871578 * Progression.W P 9
      21 ∧
    Progression.G P 9 11 11 = 60613734244517147429 / 1028317338117484306970 * Progression.W P 9
      21 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 20 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 19 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 18 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 17 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 16 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 15 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 14 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 13 (by decide) (by decide)
  have h10 := projected_G_second P (g := 9) (by decide) 10 12 (by decide) (by decide)
  have h11 := projected_G_second P (g := 9) (by decide) 11 11 (by decide) (by decide)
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
