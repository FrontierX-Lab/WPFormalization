import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows2

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_15 :
    Progression.G P 9 2 13 = 116694463327689988307284846013893 /
      3744941002299951571978415295847208 * Progression.W P 9 14 ∧
    Progression.G P 9 3 12 = 253062936182816737502837724655063 /
      6085529128737421304464924855751713 * Progression.W P 9 14 ∧
    Progression.G P 9 4 11 = 4881576434500850184652000050550717 /
      121710582574748426089298497115034260 * Progression.W P 9 14 ∧
    Progression.G P 9 5 10 = 981689656333136357915153094757659 /
      24342116514949685217859699423006852 * Progression.W P 9 14 ∧
    Progression.G P 9 6 9 = 18894280257156892846655627234011 / 468117625287493946497301911980901
      * Progression.W P 9 14 ∧
    Progression.G P 9 7 8 = 75562498021682226480482051210453 /
      1872470501149975785989207647923604 * Progression.W P 9 14 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 13 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 12 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 11 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 10 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 9 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7) / 48

theorem genus9_row_16 :
    Progression.G P 9 2 14 = 19083237747903393270865849975 / 579411242237425029318628576547 *
      Progression.W P 9 15 ∧
    Progression.G P 9 3 13 = 1477490290311254817330152108549 / 33605852049770651700480457439726
      * Progression.W P 9 15 ∧
    Progression.G P 9 4 12 = 1420875042729834672306913967945 / 33605852049770651700480457439726
      * Progression.W P 9 15 ∧
    Progression.G P 9 5 11 = 7148237134829781705869120054597 / 168029260248853258502402287198630
      * Progression.W P 9 15 ∧
    Progression.G P 9 6 10 = 164561296477709889819821153390451 /
      3864672985723624945555252605568490 * Progression.W P 9 15 ∧
    Progression.G P 9 7 9 = 164520431262441004998210648377381 /
      3864672985723624945555252605568490 * Progression.W P 9 15 ∧
    Progression.G P 9 8 8 = 164540164540087607803344738838601 /
      3864672985723624945555252605568490 * Progression.W P 9 15 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 14 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 13 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 12 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 11 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 10 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 9 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 3 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 5 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 7 * h8) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
