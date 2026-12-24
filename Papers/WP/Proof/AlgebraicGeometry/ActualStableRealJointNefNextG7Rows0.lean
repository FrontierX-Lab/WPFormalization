import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Scale

/-! Genus 7. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem swap_G7 (i v : ℕ) (_h : v < i) : Progression.G P 7 i v = Progression.G P 7 v i :=
  G_symm P 7 i v

theorem genus7_row_4 :
    Progression.G P 7 2 2 = 186060241197927006034335832569 / 27865961304958502288884904217358 *
      Progression.W P 7 3 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2
  simp only [genus7_scale]
  linear_combination -(1 * h2) / 48

theorem genus7_row_5 :
    Progression.G P 7 2 3 = 71281356994943012473844160811 / 4064359155050694961265094527986 *
      Progression.W P 7 4 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2
  simp only [genus7_scale]
  linear_combination -(2 * h2) / 48

theorem genus7_row_6 :
    Progression.G P 7 2 4 = 9713459222390524473994884853 / 442402496062343242978845216118 *
      Progression.W P 7 5 ∧
    Progression.G P 7 3 3 = 1005061477255139366148833413 / 34030961235564864844526555086 *
      Progression.W P 7 5 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem genus7_row_7 :
    Progression.G P 7 2 5 = 1436754424979883898982692667 / 56494954857317217463747828442 *
      Progression.W P 7 6 ∧
    Progression.G P 7 3 4 = 1898496314146237143050486601 / 56494954857317217463747828442 *
      Progression.W P 7 6 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem genus7_row_8 :
    Progression.G P 7 2 6 = 174999281702133626727563527 / 6143534451586018098158163308 *
      Progression.W P 7 7 ∧
    Progression.G P 7 3 5 = 231388881119448047440163373 / 6143534451586018098158163308 *
      Progression.W P 7 7 ∧
    Progression.G P 7 4 4 = 280593804042774413757982718 / 7679418064482522622697704135 *
      Progression.W P 7 7 := by
  have h2 := projected_G_second P (g := 7) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 7) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 7) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G7,
    projected_G_one] at h2 h3 h4
  simp only [genus7_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
