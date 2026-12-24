import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows4

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_19 :
    Progression.G P 9 2 17 = 7984497960349398313039 / 205160544710197272567860 * Progression.W P
      9 18 ∧
    Progression.G P 9 3 16 = 2668519268436277337282 / 51290136177549318141965 * Progression.W P
      9 18 ∧
    Progression.G P 9 4 15 = 27933942211636461568476 / 564191497953042499561615 * Progression.W
      P 9 18 ∧
    Progression.G P 9 5 14 = 158815115844244934618687 / 3179988443008057724801830 *
      Progression.W P 9 18 ∧
    Progression.G P 9 6 13 = 2305862228689368655364452 / 46109832423616837009626535 *
      Progression.W P 9 18 ∧
    Progression.G P 9 7 12 = 79467229615988026555584 / 1589994221504028862400915 * Progression.W
      P 9 18 ∧
    Progression.G P 9 8 11 = 2305178051180582434692086 / 46109832423616837009626535 *
      Progression.W P 9 18 ∧
    Progression.G P 9 9 10 = 530185726503417970565588083 / 10605261457431872512214103050 *
      Progression.W P 9 18 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 17 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 16 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 15 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 14 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 13 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 12 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 11 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus9_scale]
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

theorem genus9_row_20 :
    Progression.G P 9 2 18 = 4653035598854596358 / 112986252531954757033 * Progression.W P 9 19 ∧
    Progression.G P 9 3 17 = 460690211314100478857 / 8360982687364652020442 * Progression.W P 9
      19 ∧
    Progression.G P 9 4 16 = 1157933878656937749 / 22177672910781570346 * Progression.W P 9 19 ∧
    Progression.G P 9 5 15 = 440805892912534706377 / 8360982687364652020442 * Progression.W P 9
      19 ∧
    Progression.G P 9 6 14 = 1052744588872996256321 / 19937727946792631741054 * Progression.W P
      9 19 ∧
    Progression.G P 9 7 13 = 1051947808594121234289 / 19937727946792631741054 * Progression.W P
      9 19 ∧
    Progression.G P 9 8 12 = 824790705921406207693 / 15626867850188819472718 * Progression.W P 9
      19 ∧
    Progression.G P 9 9 11 = 152586055036252236181641 / 2890970552284931602452830 *
      Progression.W P 9 19 ∧
    Progression.G P 9 10 10 = 834576364405937484141 / 15812680785387259656698 * Progression.W P
      9 19 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 18 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 17 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 16 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 15 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 14 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 13 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 12 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 11 (by decide) (by decide)
  have h10 := projected_G_second P (g := 9) (by decide) 10 10 (by decide) (by decide)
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
