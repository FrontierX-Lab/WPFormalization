import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Rows1

/-! Genus 8. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus8_row_13 :
    Progression.G P 8 2 11 = 58169525456721111875177557 / 1711418667596449520964060960 *
      Progression.W P 8 12 ∧
    Progression.G P 8 3 10 = 19542812642296831516346559773 / 432988922901901728803907422880 *
      Progression.W P 8 12 ∧
    Progression.G P 8 4 9 = 1343124877683910781758108387 / 30927780207278694914564815920 *
      Progression.W P 8 12 ∧
    Progression.G P 8 5 8 = 2580709948627090664686857761 / 59043944032077508473260103120 *
      Progression.W P 8 12 ∧
    Progression.G P 8 6 7 = 2582676103176849523947643151 / 59043944032077508473260103120 *
      Progression.W P 8 12 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

theorem genus8_row_14 :
    Progression.G P 8 2 12 = 139756944427264562266743 / 3852134091263073137616182 *
      Progression.W P 8 13 ∧
    Progression.G P 8 3 11 = 44540206189645926576335429 / 924512181903137553027883680 *
      Progression.W P 8 13 ∧
    Progression.G P 8 4 10 = 1350194725961753725216031723 / 29237697752686725114506821380 *
      Progression.W P 8 13 ∧
    Progression.G P 8 5 9 = 494627766797166964820051639 / 10631890091886081859820662320 *
      Progression.W P 8 13 ∧
    Progression.G P 8 6 8 = 371336103932448956766106091 / 7973917568914561394865496740 *
      Progression.W P 8 13 ∧
    Progression.G P 8 7 7 = 1484694299707671273157755773 / 31895670275658245579461986960 *
      Progression.W P 8 13 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

theorem genus8_row_15 :
    Progression.G P 8 2 13 = 13254949071213579085176 / 342401893011683255129929 * Progression.W
      P 8 14 ∧
    Progression.G P 8 3 12 = 17603067207061727682715 / 342401893011683255129929 * Progression.W
      P 8 14 ∧
    Progression.G P 8 4 11 = 201643322553031257949405 / 4108822716140199061559148 *
      Progression.W P 8 14 ∧
    Progression.G P 8 5 10 = 1559102733177323072122951 / 31500974157074859471953468 *
      Progression.W P 8 14 ∧
    Progression.G P 8 6 9 = 7804178391552400472476463 / 157504870785374297359767340 *
      Progression.W P 8 14 ∧
    Progression.G P 8 7 8 = 1333995309733323926407756591 / 26933332904299004848520215140 *
      Progression.W P 8 14 := by
  have h2 := projected_G_second P (g := 8) (by decide) 2 13 (by decide) (by decide)
  have h3 := projected_G_second P (g := 8) (by decide) 3 12 (by decide) (by decide)
  have h4 := projected_G_second P (g := 8) (by decide) 4 11 (by decide) (by decide)
  have h5 := projected_G_second P (g := 8) (by decide) 5 10 (by decide) (by decide)
  have h6 := projected_G_second P (g := 8) (by decide) 6 9 (by decide) (by decide)
  have h7 := projected_G_second P (g := 8) (by decide) 7 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D, mul_zero,
    zero_mul, zero_add, add_zero, swap_G8, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus8_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
