import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveSmallRows

/-! The three central genus-five diagonals from their projected second differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem five_row_9 :
    Progression.G P 5 2 7 = 375781435275/6608118899684 * Progression.W P 5 8 ∧
    Progression.G P 5 3 6 = 242484721501/3304059449842 * Progression.W P 5 8 ∧
    Progression.G P 5 4 5 = 2961846251731/42952772847946 * Progression.W P 5 8 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem five_row_10 :
    Progression.G P 5 2 8 = 12942091274/199698319929 * Progression.W P 5 9 ∧
    Progression.G P 5 3 7 = 565381209551/6789742877586 * Progression.W P 5 9 ∧
    Progression.G P 5 4 6 = 10285646177/133132213286 * Progression.W P 5 9 ∧
    Progression.G P 5 5 5 = 2321518400111/29422219136206 * Progression.W P 5 9 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 5) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4 h5
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem five_row_11 :
    Progression.G P 5 2 9 = 93739/1270364 * Progression.W P 5 10 ∧
    Progression.G P 5 3 8 = 3425639/36205374 * Progression.W P 5 10 ∧
    Progression.G P 5 4 7 = 26485039/307745679 * Progression.W P 5 10 ∧
    Progression.G P 5 5 6 = 27338500/307745679 * Progression.W P 5 10 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 5) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4 h5
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
