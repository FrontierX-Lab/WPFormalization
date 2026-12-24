import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows4

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_19 :
    Progression.G P 10 2 17 = 471130125548238861135350979603 / 14910787990674866371822148675722
      * Progression.W P 10 18 ∧
    Progression.G P 10 3 16 = 35070671230428508717679609525263 /
      827548733482455083636129251502571 * Progression.W P 10 18 ∧
    Progression.G P 10 4 15 = 269935491869823370687242533208761 /
      6620389867859640669089034012020568 * Progression.W P 10 18 ∧
    Progression.G P 10 5 14 = 8415629132353662729499266637703663 /
      205232085903648860741760054372637608 * Progression.W P 10 18 ∧
    Progression.G P 10 6 13 = 4697760308854138941666549078486565 /
      114456355600111864644443107246278666 * Progression.W P 10 18 ∧
    Progression.G P 10 7 12 = 4696486292192222585862008263013749 /
      114456355600111864644443107246278666 * Progression.W P 10 18 ∧
    Progression.G P 10 8 11 = 3131358841430035134617462938186931 /
      76304237066741243096295404830852444 * Progression.W P 10 18 ∧
    Progression.G P 10 9 10 = 72021490692037247970535648831072693 /
      1754997452535048591214794311109606212 * Progression.W P 10 18 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 17 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 16 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 15 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 14 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 13 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 12 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 11 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 10 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus10_scale]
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
