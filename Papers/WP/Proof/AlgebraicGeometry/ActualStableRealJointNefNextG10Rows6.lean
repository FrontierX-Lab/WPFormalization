import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows5

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_20 :
    Progression.G P 10 2 18 = 630152450557778232743597712559 / 18998679920459447889756921874366
      * Progression.W P 10 19 ∧
    Progression.G P 10 3 17 = 31290648321522418585854556249071 /
      702951157056999571921006109351542 * Progression.W P 10 19 ∧
    Progression.G P 10 4 16 = 60046576928390697925876441943853 /
      1405902314113999143842012218703084 * Progression.W P 10 19 ∧
    Progression.G P 10 5 15 = 120846547631004304647255525572103 /
      2811804628227998287684024437406168 * Progression.W P 10 19 ∧
    Progression.G P 10 6 14 = 144237924372505917063142222303365 /
      3352536287502613343007875290753508 * Progression.W P 10 19 ∧
    Progression.G P 10 7 13 = 4181468556312923846398874641486473 /
      97223552337575786947228383431851732 * Progression.W P 10 19 ∧
    Progression.G P 10 8 12 = 4182076125590214731262139512730701 /
      97223552337575786947228383431851732 * Progression.W P 10 19 ∧
    Progression.G P 10 9 11 = 2091052906226874461943980687551157 /
      48611776168787893473614191715925866 * Progression.W P 10 19 ∧
    Progression.G P 10 10 10 = 96187872507287226288477011580792441 /
      2236141703764243099786252818932589836 * Progression.W P 10 19 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 18 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 17 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 16 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 15 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 14 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 13 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 12 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 11 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 10 (by decide) (by decide)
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
