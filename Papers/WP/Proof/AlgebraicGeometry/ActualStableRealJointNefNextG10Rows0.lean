import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Scale

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem swap_G10 (i v : ℕ) (_h : v < i) : Progression.G P 10 i v = Progression.G P 10 v i :=
  G_symm P 10 i v

theorem genus10_row_4 :
    Progression.G P 10 2 2 = (38316797485 * 10 ^ 43 +
      8715601111104880779857355644009190142643903) / (8757561211551 * 10 ^ 43 +
      9298869193128264718059737306207503109375654) * Progression.W P 10 3 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one] at h2
  simp only [genus10_scale]
  linear_combination -(1 * h2) / 48

theorem genus10_row_5 :
    Progression.G P 10 2 3 = (234179230807 * 10 ^ 43 +
      3777102304398851018799987418831580271797149) / (20854986510638 * 10 ^ 43 +
      8908348210691650196713726163588701144283421) * Progression.W P 10 4 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one] at h2
  simp only [genus10_scale]
  linear_combination -(2 * h2) / 48

theorem genus10_row_6 :
    Progression.G P 10 2 4 = 7549816869935496613585536575424975722710433353055225 / (54338751724
      * 10 ^ 43 + 6566491193506536648956475347072259461832226) * Progression.W P 10 5 ∧
    Progression.G P 10 3 3 = 5084972016710627831866144770737400008208692996723716 / (27169375862
      * 10 ^ 43 + 3283245596753268324478237673536129730916113) * Progression.W P 10 5 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one] at h2 h3
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem genus10_row_7 :
    Progression.G P 10 2 5 = 704616295889502249972100166089741532938965865796953 /
      44568712423341776849407214949195006269314720337473687 * Progression.W P 10 6 ∧
    Progression.G P 10 3 4 = 940482604276233999629852949300017206955303887664547 /
      44568712423341776849407214949195006269314720337473687 * Progression.W P 10 6 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one] at h2 h3
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem genus10_row_8 :
    Progression.G P 10 2 6 = 775578795275938186291274829164052150145801984561 /
      44672872121055655938349969077017198384704504691910 * Progression.W P 10 7 ∧
    Progression.G P 10 3 5 = 60623039655324754727075021938630771378700229132089 /
      2613363019081755872393473191005506105505213524476735 * Progression.W P 10 7 ∧
    Progression.G P 10 4 4 = 23830053872917417835402952145351499121297221783267 /
      1045345207632702348957389276402202442202085409790694 * Progression.W P 10 7 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
