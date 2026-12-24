import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows3

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_17 :
    Progression.G P 10 2 15 = 10568127061544174181128544983288961 /
      368354826208463684448278946002851064 * Progression.W P 10 16 ∧
    Progression.G P 10 3 14 = 69315981421932573330468242760795299 /
      1802999938809848560720523262013955208 * Progression.W P 10 16 ∧
    Progression.G P 10 4 13 = 258470183166790316611992942795629531317 /
      6954170763989585898699058221587825237256 * Progression.W P 10 16 ∧
    Progression.G P 10 5 12 = 259681638843082810236100525495411980011 /
      6954170763989585898699058221587825237256 * Progression.W P 10 16 ∧
    Progression.G P 10 6 11 = 43313434665341560260271329589735985151 /
      1159028460664930983116509703597970872876 * Progression.W P 10 16 ∧
    Progression.G P 10 7 10 = 6186565423666103659025722639523793233 /
      165575494380704426159501386228281553268 * Progression.W P 10 16 ∧
    Progression.G P 10 8 9 = 299372745924625901455245268426172911 /
      8011717470034085136750067075562010642 * Progression.W P 10 16 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 15 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 14 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 13 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 12 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 11 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 10 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8) / 48

theorem genus10_row_18 :
    Progression.G P 10 2 16 = 1241639315031127629411093497211107 /
      41241144925944263862111432180970778 * Progression.W P 10 17 ∧
    Progression.G P 10 3 15 = 6658063824402891638122850024520911 /
      164964579703777055448445728723883112 * Progression.W P 10 17 ∧
    Progression.G P 10 4 14 = 99539620402335479534872913538637237 /
      2556950985408544359450908795220188236 * Progression.W P 10 17 ∧
    Progression.G P 10 5 13 = 5803119946387134746778496558094470933 /
      148303157153695572848152710122770917688 * Progression.W P 10 17 ∧
    Progression.G P 10 6 12 = 2904024199226164557309314978627561105 /
      74151578576847786424076355061385458844 * Progression.W P 10 17 ∧
    Progression.G P 10 7 11 = 2903399245900012217769371977030377899 /
      74151578576847786424076355061385458844 * Progression.W P 10 17 ∧
    Progression.G P 10 8 10 = 1451833950663612917069144233749928329 /
      37075789288423893212038177530692729422 * Progression.W P 10 17 ∧
    Progression.G P 10 9 9 = 725921330933810371490866375187907674 /
      18537894644211946606019088765346364711 * Progression.W P 10 17 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 16 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 15 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 14 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 13 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 12 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 11 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 10 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 9 (by decide) (by decide)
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
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 2 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 3 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 4 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 5 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 6 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 7 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 8 *
      h9) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
