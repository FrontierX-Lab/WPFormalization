import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Scale

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem swap_G9 (i v : ℕ) (_h : v < i) : Progression.G P 9 i v = Progression.G P 9 v i :=
  G_symm P 9 i v

theorem genus9_row_4 :
    Progression.G P 9 2 2 = 234926190189356687667670483968590848002245903 /
      47507033429247731329424082309247758773590067858 * Progression.W P 9 3 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2
  simp only [genus9_scale]
  linear_combination -(1 * h2) / 48

theorem genus9_row_5 :
    Progression.G P 9 2 3 = 143662027287666217395910857802078520269627183 /
      11257987516599198217883627520669812399900083128 * Progression.W P 9 4 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2
  simp only [genus9_scale]
  linear_combination -(2 * h2) / 48

theorem genus9_row_6 :
    Progression.G P 9 2 4 = 548076466353718092549062279539445217620064611 /
      34614180848711188359718659332967709234345297445 * Progression.W P 9 5 ∧
    Progression.G P 9 3 3 = 1476105471723664958720603036520419608607147713 /
      69228361697422376719437318665935418468690594890 * Progression.W P 9 5 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem genus9_row_7 :
    Progression.G P 9 2 5 = 53025973490160712340046276912938662511393467 /
      2930763623629854804480238119218940091064552132 * Progression.W P 9 6 ∧
    Progression.G P 9 3 4 = 194190835379383082680626505930522003091067933 /
      8059599964982100712320654827852085250427518363 * Progression.W P 9 6 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem genus9_row_8 :
    Progression.G P 9 2 6 = 5848576304320663194057674452834126831486 /
      292994160062691630866305361021136792381149 * Progression.W P 9 7 ∧
    Progression.G P 9 3 5 = 202695555262960802743756947444713850852553 /
      7617848161629982402523939386549556601909874 * Progression.W P 9 7 ∧
    Progression.G P 9 4 4 = 10924171287007813197736343080050434103132971 /
      418981648889649032138816666260225613105043070 * Progression.W P 9 7 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
