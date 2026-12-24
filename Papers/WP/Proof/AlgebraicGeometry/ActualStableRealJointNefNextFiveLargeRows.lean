import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveMiddleRows

/-! The last three genus-five diagonals from their projected second differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem five_row_12 :
    Progression.G P 5 2 10 = 309048/3671053 * Progression.W P 5 11 ∧
    Progression.G P 5 3 9 = 791321/7342106 * Progression.W P 5 11 ∧
    Progression.G P 5 4 8 = 13390409/139500014 * Progression.W P 5 11 ∧
    Progression.G P 5 5 7 = 236755513/2371500238 * Progression.W P 5 11 ∧
    Progression.G P 5 6 6 = 237166561/2371500238 * Progression.W P 5 11 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 5) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 5) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4 h5 h6
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

theorem five_row_13 :
    Progression.G P 5 2 11 = 193/2000 * Progression.W P 5 12 ∧
    Progression.G P 5 3 10 = 2847/23000 * Progression.W P 5 12 ∧
    Progression.G P 5 4 9 = 2447/23000 * Progression.W P 5 12 ∧
    Progression.G P 5 5 8 = 6211/54625 * Progression.W P 5 12 ∧
    Progression.G P 5 6 7 = 833971/7429000 * Progression.W P 5 12 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 5) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 5) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4 h5 h6
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

theorem five_row_14 :
    Progression.G P 5 2 12 = 1/9 * Progression.W P 5 13 ∧
    Progression.G P 5 3 11 = 13/90 * Progression.W P 5 13 ∧
    Progression.G P 5 4 10 = 27/230 * Progression.W P 5 13 ∧
    Progression.G P 5 5 9 = 89/690 * Progression.W P 5 13 ∧
    Progression.G P 5 6 8 = 571/4370 * Progression.W P 5 13 ∧
    Progression.G P 5 7 7 = 1827/14858 * Progression.W P 5 13 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 5) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 5) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 5) (by decide) 7 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4 h5 h6 h7
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
