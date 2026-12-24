import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourSmallRows

/-! The last four genus-four diagonals from their projected second differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem four_row_8 :
    Progression.G P 4 2 6 = 10871/137160 * Progression.W P 4 7 ∧
    Progression.G P 4 3 5 = 2130733/21396960 * Progression.W P 4 7 ∧
    Progression.G P 4 4 4 = 806107/9052560 * Progression.W P 4 7 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 4) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3 h4
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

theorem four_row_9 :
    Progression.G P 4 2 7 = 103172/1079483 * Progression.W P 4 8 ∧
    Progression.G P 4 3 6 = 128798/1079483 * Progression.W P 4 8 ∧
    Progression.G P 4 4 5 = 5977343/56133116 * Progression.W P 4 8 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 4) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3 h4
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem four_row_10 :
    Progression.G P 4 2 8 = 42/361 * Progression.W P 4 9 ∧
    Progression.G P 4 3 7 = 2642/18411 * Progression.W P 4 9 ∧
    Progression.G P 4 4 6 = 2243/18411 * Progression.W P 4 9 ∧
    Progression.G P 4 5 5 = 4927/36822 * Progression.W P 4 9 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 4) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 4) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3 h4 h5
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem four_row_11 :
    Progression.G P 4 2 9 = 1/7 * Progression.W P 4 10 ∧
    Progression.G P 4 3 8 = 24/133 * Progression.W P 4 10 ∧
    Progression.G P 4 4 7 = 303/2261 * Progression.W P 4 10 ∧
    Progression.G P 4 5 6 = 366/2261 * Progression.W P 4 10 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 4) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 4) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3 h4 h5
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
