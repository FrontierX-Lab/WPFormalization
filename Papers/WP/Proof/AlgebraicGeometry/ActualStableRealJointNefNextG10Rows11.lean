import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows10

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_25 :
    Progression.G P 10 2 23 = 32361613921127 / 759963268505504 * Progression.W P 10 24 ∧
    Progression.G P 10 3 22 = 2052172402248069 / 35718273619758688 * Progression.W P 10 24 ∧
    Progression.G P 10 4 21 = 1933772035442985 / 35718273619758688 * Progression.W P 10 24 ∧
    Progression.G P 10 5 20 = 84011012616544989 / 1535885765649623584 * Progression.W P 10 24 ∧
    Progression.G P 10 6 19 = 5261543804380617 / 95992860353101474 * Progression.W P 10 24 ∧
    Progression.G P 10 7 18 = 215469759347109381 / 3935707274477160434 * Progression.W P 10 24 ∧
    Progression.G P 10 8 17 = 63808731136670010201 / 1164969353245239488464 * Progression.W P 10
      24 ∧
    Progression.G P 10 9 16 = 63808868750280675171 / 1164969353245239488464 * Progression.W P 10
      24 ∧
    Progression.G P 10 10 15 = 63806417787916919943 / 1164969353245239488464 * Progression.W P
      10 24 ∧
    Progression.G P 10 11 14 = 46001763975969551931 / 839861626758195910288 * Progression.W P 10
      24 ∧
    Progression.G P 10 12 13 = 7170450883212609302715 / 130913431070933787516142 * Progression.W
      P 10 24 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 23 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 22 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 21 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 20 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 19 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 18 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 17 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 16 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 15 (by decide) (by decide)
  have h11 := projected_G_second P (g := 10) (by decide) 11 14 (by decide) (by decide)
  have h12 := projected_G_second P (g := 10) (by decide) 12 13 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 2 * h8 + 2 * h9 +
      2 * h10 + 2 * h11 + 2 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 4 * h11 + 4 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 6 * h11 + 6 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 8 * h11 + 8 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 10 * h11 + 10 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 12 * h11 + 12 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 14 * h11 + 14 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 16 * h11 + 16 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 18 * h11 + 18 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 20 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 22 * h12) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
