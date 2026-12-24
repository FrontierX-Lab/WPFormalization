import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows0

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_9 :
    Progression.G P 8 2 7 = 203444099995997481692564408910393 /
      7945548018639284794640789502429920 * Progression.W P 8 8 ∧
    Progression.G P 8 3 6 = 270335699063501210666147953481693 /
      7945548018639284794640789502429920 * Progression.W P 8 8 ∧
    Progression.G P 8 4 5 = 65865216392779079626681039697321 /
      1986387004659821198660197375607480 * Progression.W P 8 8 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem genus8_row_10 :
    Progression.G P 8 2 8 = 8039991878892667282107626098187 / 290667236654080715656435722469965
      * Progression.W P 8 9 ∧
    Progression.G P 8 3 7 = 213611288593106651415465479639707 /
      5813344733081614313128714449399300 * Progression.W P 8 9 ∧
    Progression.G P 8 4 6 = 34602627202320581630804034949301 / 968890788846935718854785741566550
      * Progression.W P 8 9 ∧
    Progression.G P 8 5 5 = 3472234356696167211267936122399 / 96889078884693571885478574156655 *
      Progression.W P 8 9 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem genus8_row_11 :
    Progression.G P 8 2 9 = 374064188915650039140687652539 / 12589353864852370101549212108095 *
      Progression.W P 8 10 ∧
    Progression.G P 8 3 8 = 496838806202328615825844988676 / 12589353864852370101549212108095 *
      Progression.W P 8 10 ∧
    Progression.G P 8 4 7 = 2887753920164892692371070881703 / 75536123189114220609295272648570 *
      Progression.W P 8 10 ∧
    Progression.G P 8 5 6 = 20313113196556030434878242822901 / 528752862323799544265066908539990
      * Progression.W P 8 10 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

theorem genus8_row_12 :
    Progression.G P 8 2 10 = 152434539962907981474451258901 / 4792029940181559867947814036246 *
      Progression.W P 8 11 ∧
    Progression.G P 8 3 9 = 33739702062317365370802514563 / 798671656696926644657969006041 *
      Progression.W P 8 11 ∧
    Progression.G P 8 4 8 = 2931979726730038874164886912821 / 71880449102723398019217210543690 *
      Progression.W P 8 11 ∧
    Progression.G P 8 5 7 = 29779261699131267557843460351 / 726065142451751495143608187310 *
      Progression.W P 8 11 ∧
    Progression.G P 8 6 6 = 89419214306807445049866156823 / 2178195427355254485430824561930 *
      Progression.W P 8 11 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
