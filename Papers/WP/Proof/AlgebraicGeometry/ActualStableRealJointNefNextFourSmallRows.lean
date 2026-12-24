import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourScale

/-! The first four genus-four diagonals from their projected second differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem swap_G4 (i v : ℕ) (_h : v < i) : Progression.G P 4 i v = Progression.G P 4 v i :=
  G_symm P 4 i v

theorem four_row_4 :
    Progression.G P 4 2 2 = 742704627/53405317258 * Progression.W P 4 3 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2
  simp only [four_scale]
  linear_combination -(1 * h2) / 48

theorem four_row_5 :
    Progression.G P 4 2 3 = 4618290739/115837498366 * Progression.W P 4 4 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2
  simp only [four_scale]
  linear_combination -(2 * h2) / 48

theorem four_row_6 :
    Progression.G P 4 2 4 = 3155854249/60526465246 * Progression.W P 4 5 ∧
    Progression.G P 4 3 3 = 4209233263/60526465246 * Progression.W P 4 5 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem four_row_7 :
    Progression.G P 4 2 5 = 72845651/1120251704 * Progression.W P 4 6 ∧
    Progression.G P 4 3 4 = 77294721/947905288 * Progression.W P 4 6 := by
  have h2 := projected_G_second P (g := 4) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 4) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,mul_zero,zero_mul,zero_add,
    add_zero,swap_G4,projected_G_one] at h2 h3
  simp only [four_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
