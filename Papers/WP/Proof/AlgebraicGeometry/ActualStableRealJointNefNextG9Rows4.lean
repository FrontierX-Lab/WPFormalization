import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows3

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_17 :
    Progression.G P 9 2 15 = 123608771952749905749868181 / 3550925512687793323732604512 *
      Progression.W P 9 16 ∧
    Progression.G P 9 3 14 = 6396217279326998555992852241 / 137598363616651991294638424840 *
      Progression.W P 9 16 ∧
    Progression.G P 9 4 13 = 355632766605128419731168786177 / 7980705089765815495089028640720 *
      Progression.W P 9 16 ∧
    Progression.G P 9 5 12 = 71618547949148682128240031385 / 1596141017953163099017805728144 *
      Progression.W P 9 16 ∧
    Progression.G P 9 6 11 = 44808035795775225100631942393 / 997588136220726936886128580090 *
      Progression.W P 9 16 ∧
    Progression.G P 9 7 10 = 8241953635293254656231287628599 / 183556217064613756387047658736560
      * Progression.W P 9 16 ∧
    Progression.G P 9 8 9 = 1648657628443438632241074228683 / 36711243412922751277409531747312 *
      Progression.W P 9 16 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 15 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 14 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 13 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 12 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 11 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 10 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8) / 48

theorem genus9_row_18 :
    Progression.G P 9 2 16 = 2205084170798254401729583 / 59921546781898850180646983 *
      Progression.W P 9 17 ∧
    Progression.G P 9 3 15 = 9258904230972938404181327 / 188324861314539243424890518 *
      Progression.W P 9 17 ∧
    Progression.G P 9 4 14 = 9596819613520816357494236613 / 204332474526275079116006212030 *
      Progression.W P 9 17 ∧
    Progression.G P 9 5 13 = 5099369141913571579709367763 / 107738941113854132624803275434 *
      Progression.W P 9 17 ∧
    Progression.G P 9 6 12 = 729330843150192934625805713 / 15391277301979161803543325062 *
      Progression.W P 9 17 ∧
    Progression.G P 9 7 11 = 25515624806136456261388453833 / 538694705569270663124016377170 *
      Progression.W P 9 17 ∧
    Progression.G P 9 8 10 = 586978134963677515315210322539 / 12389978228093225251852376674910 *
      Progression.W P 9 17 ∧
    Progression.G P 9 9 9 = 419272061224931784975749683621 / 8849984448638018037037411910650 *
      Progression.W P 9 17 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 16 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 15 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 14 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 13 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 12 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 11 (by decide) (by decide)
  have h8 := projected_G_second P (g := 9) (by decide) 8 10 (by decide) (by decide)
  have h9 := projected_G_second P (g := 9) (by decide) 9 9 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7 h8 h9
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 1 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 2 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 3 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 4 * h9)
      / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 5 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 6 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 7 *
      h9) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 8 *
      h9) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
