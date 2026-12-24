import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveScale

/-! The first five genus-five diagonals from their projected second differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem swap_G5 (i v : ℕ) (_h : v < i) : Progression.G P 5 i v = Progression.G P 5 v i :=
  G_symm P 5 i v

theorem five_row_4 :
    Progression.G P 5 2 2 = 139467607884511/13652224028210090 * Progression.W P 5 3 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2
  simp only [five_scale]
  linear_combination -(1 * h2) / 48

theorem five_row_5 :
    Progression.G P 5 2 3 = 430625576318113/15396974113697928 * Progression.W P 5 4 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2
  simp only [five_scale]
  linear_combination -(2 * h2) / 48

theorem five_row_6 :
    Progression.G P 5 2 4 = 103231654409931/2889186494515261 * Progression.W P 5 5 ∧
    Progression.G P 5 3 3 = 276786966791753/5778372989030522 * Progression.W P 5 5 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem five_row_7 :
    Progression.G P 5 2 5 = 50022381576237/1170035845097452 * Progression.W P 5 6 ∧
    Progression.G P 5 3 4 = 16177640520371/292508961274363 * Progression.W P 5 6 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem five_row_8 :
    Progression.G P 5 2 6 = 11583102740/233193011307 * Progression.W P 5 7 ∧
    Progression.G P 5 3 5 = 1009160331495/15701662761338 * Progression.W P 5 7 ∧
    Progression.G P 5 4 4 = 14257838703563/235524941420070 * Progression.W P 5 7 := by
  have h2 := projected_G_second P (g := 5) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 5) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 5) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC,jetDB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,projectedC_excess,projectedB_excess,
    projectedD_excess,four_input_B,four_input_C,four_input_D,
    five_input_B,five_input_C,five_input_D,
    mul_zero,zero_mul,zero_add,add_zero,swap_G5,projected_G_one]
    at h2 h3 h4
  simp only [five_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
