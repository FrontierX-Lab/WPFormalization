import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows0

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_9 :
    Progression.G P 10 2 7 = 37427761628095921765207058031328046134932950596673 /
      1999403182610656297544553010421291783735064686783588 * Progression.W P 10 8 ∧
    Progression.G P 10 3 6 = 50037016860466446444889785622829979839161017183293 /
      1999403182610656297544553010421291783735064686783588 * Progression.W P 10 8 ∧
    Progression.G P 10 4 5 = 319247069799545558257533429318473398491852254756611 /
      12996120686969265934039594567738396594277920464093322 * Progression.W P 10 8 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 5 (by decide) (by decide)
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
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem genus10_row_10 :
    Progression.G P 10 2 8 = 373337594282956680545310787771922214181832148547 /
      18688571094026856548365232329239736345103077031018 * Progression.W P 10 9 ∧
    Progression.G P 10 3 7 = 2995472254920392318826278542986850021496462558635 /
      112131426564161139290191393975438418070618462186108 * Progression.W P 10 9 ∧
    Progression.G P 10 4 6 = 5136828389909328430602439770972438051059225761792 /
      196229996487281993757834939457017231623582308825689 * Progression.W P 10 9 ∧
    Progression.G P 10 5 5 = 5145977978242031074248223102693904826671876670349 /
      196229996487281993757834939457017231623582308825689 * Progression.W P 10 9 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem genus10_row_11 :
    Progression.G P 10 2 9 = 354212540438018603456940049534070962808054427517 /
      16720325227661566757657929006737149956925269063216 * Progression.W P 10 10 ∧
    Progression.G P 10 3 8 = 473798125796119804057038300032796332185653997035 /
      16720325227661566757657929006737149956925269063216 * Progression.W P 10 10 ∧
    Progression.G P 10 4 7 = 926816747969044908279149110719720841632895555563 /
      33440650455323133515315858013474299913850538126432 * Progression.W P 10 10 ∧
    Progression.G P 10 5 6 = 929121716482735633895696771996199051683298301011 /
      33440650455323133515315858013474299913850538126432 * Progression.W P 10 10 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
