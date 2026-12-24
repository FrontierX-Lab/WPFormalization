import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Scale

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem swap_G8 (i v : ℕ) (_h : v < i) : Progression.G P 8 i v = Progression.G P 8 v i :=
  G_symm P 8 i v

theorem genus8_row_4 :
    Progression.G P 8 2 2 = 21026331643206071275212556329328810495 /
      3699479658953046244406201158883939521616 * Progression.W P 8 3 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 2 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2
  simp only [genus8_scale]
  linear_combination -(1 * h2) / 48

theorem genus8_row_5 :
    Progression.G P 8 2 3 = 13546825213919847641471775131092096474 /
      916892684870776366407374805127639578321 * Progression.W P 8 4 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2
  simp only [genus8_scale]
  linear_combination -(2 * h2) / 48

theorem genus8_row_6 :
    Progression.G P 8 2 4 = 526125543963484431436936134605395221 /
      28592244328406817615459585873950807872 * Progression.W P 8 5 ∧
    Progression.G P 8 3 3 = 177045017933869018381150097844753613 /
      7148061082101704403864896468487701968 * Progression.W P 8 5 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 4 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 3 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 1 * h3) / 48
  · linear_combination -(2 * h2 + 2 * h3) / 48

theorem genus8_row_7 :
    Progression.G P 8 2 5 = 5920748444586490986514803849744228 /
      280007282693941428416903032340039647 * Progression.W P 8 6 ∧
    Progression.G P 8 3 4 = 86458789607712694743874097406900991 /
      3080080109633355712585933355740436117 * Progression.W P 8 6 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 5 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3) / 48
  · linear_combination -(2 * h2 + 4 * h3) / 48

theorem genus8_row_8 :
    Progression.G P 8 2 6 = 39623344930666559105391366910651 /
      1687887549017548165059031180758834 * Progression.W P 8 7 ∧
    Progression.G P 8 3 5 = 8773963208385727950753410390720 / 281314591502924694176505196793139
      * Progression.W P 8 7 ∧
    Progression.G P 8 4 4 = 565169362067876993520878201601307 /
      18566763039193029815649342988347174 * Progression.W P 8 7 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 6 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 5 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 4 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 1 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 3 * h4) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
