import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Rows1

/-! Genus 7. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus7_row_13 :
    Progression.G P 7 2 11 = 41574968433028483 / 955388791101933984 * Progression.W P 7 12 ∧
    Progression.G P 7 3 10 = 3152350149727740529 / 54934855488361204080 * Progression.W P 7 12 ∧
    Progression.G P 7 4 9 = 29945549525146221731 / 549348554883612040800 * Progression.W P 7 12 ∧
    Progression.G P 7 5 8 = 7666768219013388885 / 139168300570515050336 * Progression.W P 7 12 ∧
    Progression.G P 7 6 7 = 978338438567165693461 / 17743958322740668917840 * Progression.W P 7
      12 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

theorem genus7_row_14 :
    Progression.G P 7 2 12 = 491235361720813 / 10440456829891537 * Progression.W P 7 13 ∧
    Progression.G P 7 3 11 = 38858376500565593 / 626427409793492220 * Progression.W P 7 13 ∧
    Progression.G P 7 4 10 = 421820420442151567 / 7203915212625160530 * Progression.W P 7 13 ∧
    Progression.G P 7 5 9 = 854273163403591339 / 14407830425250321060 * Progression.W P 7 13 ∧
    Progression.G P 7 6 8 = 1354338154874835897 / 22812398173313008345 * Progression.W P 7 13 ∧
    Progression.G P 7 7 7 = 3631307124135391103 / 61233279307313864505 * Progression.W P 7 13 :=
      by
  have h2 := projected_G_second P (g := 7) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

theorem genus7_row_15 :
    Progression.G P 7 2 13 = 1274996725217053 / 25051642415926003 * Progression.W P 7 14 ∧
    Progression.G P 7 3 12 = 1681082303503183 / 25051642415926003 * Progression.W P 7 14 ∧
    Progression.G P 7 4 11 = 7876918398253716 / 125258212079630015 * Progression.W P 7 14 ∧
    Progression.G P 7 5 10 = 4796962269156526 / 75154927247778009 * Progression.W P 7 14 ∧
    Progression.G P 7 6 9 = 368287957816409361 / 5761877755662980690 * Progression.W P 7 14 ∧
    Progression.G P 7 7 8 = 2097197623351982471 / 32842703207278989933 * Progression.W P 7 14 :=
      by
  have h2 := projected_G_second P (g := 7) (by decide) 2 13 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 12 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 11 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 10 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 9 (by decide) (by decide)
  have h7 := projected_G_second P (g := 7) (by decide) 7 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
