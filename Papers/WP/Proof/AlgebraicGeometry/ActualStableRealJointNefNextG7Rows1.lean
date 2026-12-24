import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Rows0

/-! Genus 7. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus7_row_9 :
    Progression.G P 7 2 7 = 108245776787370146105328673 / 3451507153491090749430508295 *
      Progression.W P 7 8 ∧
    Progression.G P 7 3 6 = 286173660930442893423942277 / 6903014306982181498861016590 *
      Progression.W P 7 8 ∧
    Progression.G P 7 4 5 = 55432715956376263846696783 / 1380602861396436299772203318 *
      Progression.W P 7 8 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem genus7_row_10 :
    Progression.G P 7 2 8 = 1191407485801106424747607 / 34813651130262661685393342 *
      Progression.W P 7 9 ∧
    Progression.G P 7 3 7 = 786770568862842954143041 / 17406825565131330842696671 *
      Progression.W P 7 9 ∧
    Progression.G P 7 4 6 = 31882006919831543571242291 / 731086673735515895393260182 *
      Progression.W P 7 9 ∧
    Progression.G P 7 5 5 = 32052723489407077481582197 / 731086673735515895393260182 *
      Progression.W P 7 9 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem genus7_row_11 :
    Progression.G P 7 2 9 = 489371012471366070589301 / 13170132798282618032479844 *
      Progression.W P 7 10 ∧
    Progression.G P 7 3 8 = 645944342161768196775843 / 13170132798282618032479844 *
      Progression.W P 7 10 ∧
    Progression.G P 7 4 7 = 155035462825149449939242 / 3292533199570654508119961 * Progression.W
      P 7 10 ∧
    Progression.G P 7 5 6 = 624878545909718008782915 / 13170132798282618032479844 *
      Progression.W P 7 10 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

theorem genus7_row_12 :
    Progression.G P 7 2 10 = 1454452485806695533224 / 36147840475227252679749 * Progression.W P
      7 11 ∧
    Progression.G P 7 3 9 = 1279163136509835730555 / 24098560316818168453166 * Progression.W P 7
      11 ∧
    Progression.G P 7 4 8 = 34826330325003381508906 / 686808969029317800915231 * Progression.W P
      7 11 ∧
    Progression.G P 7 5 7 = 105391504723185139062908 / 2060426907087953402745693 * Progression.W
      P 7 11 ∧
    Progression.G P 7 6 6 = 3058797933029400260821 / 59722519046027634862194 * Progression.W P 7
      11 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 7) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 7) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
