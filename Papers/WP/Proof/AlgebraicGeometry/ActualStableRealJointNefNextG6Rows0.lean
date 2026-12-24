import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Scale

/-! Genus 6. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem swap_G6 (i v : ℕ) (_h : v < i) : Progression.G P 6 i v = Progression.G P 6 v i :=
  G_symm P 6 i v

theorem genus6_row_4 :
    Progression.G P 6 2 2 = 4156198638126345890855 / 514309648030924161652618 * Progression.W P
      6 3 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2
  simp only [genus6_scale]
  linear_combination -(1 * h2) / 48

theorem genus6_row_5 :
    Progression.G P 6 2 3 = 1964916381811103212741 / 91128010631459606689594 * Progression.W P 6
      4 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2
  simp only [genus6_scale]
  linear_combination -(2 * h2) / 48

theorem genus6_row_6 :
    Progression.G P 6 2 4 = 724972771221945266667 / 26650874054017821307970 * Progression.W P 6
      5 ∧
    Progression.G P 6 3 3 = 974067198363214159133 / 26650874054017821307970 * Progression.W P 6
      5 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem genus6_row_7 :
    Progression.G P 6 2 5 = 1464955022979500219719 / 45936641921499869453096 * Progression.W P 6
      6 ∧
    Progression.G P 6 3 4 = 1921351231418469528823 / 45936641921499869453096 * Progression.W P 6
      6 := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem genus6_row_8 :
    Progression.G P 6 2 6 = 9188501632017814807 / 253786362768221379038 * Progression.W P 6 7 ∧
    Progression.G P 6 3 5 = 48223916448244522421 / 1015145451072885516152 * Progression.W P 6 7 ∧
    Progression.G P 6 4 4 = 23158852043082186583 / 507572725536442758076 * Progression.W P 6 7
      := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

theorem genus6_row_9 :
    Progression.G P 6 2 7 = 7791077923639662704 / 192664624387079903041 * Progression.W P 6 8 ∧
    Progression.G P 6 3 6 = 10211937426723052006 / 192664624387079903041 * Progression.W P 6 8 ∧
    Progression.G P 6 4 5 = 19577762427558761583 / 385329248774159806082 * Progression.W P 6 8
      := by
  have h2 := projected_G_second P (g := 6) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 6) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 6) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, mul_zero, zero_mul, zero_add,
    add_zero, swap_G6, projected_G_one] at h2 h3 h4
  simp only [genus6_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
