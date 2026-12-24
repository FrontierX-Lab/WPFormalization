import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows9

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_24 :
    Progression.G P 10 2 22 = 1035313231707737431 / 25589284670645383594 * Progression.W P 10 23 ∧
    Progression.G P 10 3 21 = 1394752660724019547 / 25589284670645383594 * Progression.W P 10 23 ∧
    Progression.G P 10 4 20 = 56761301709625089859 / 1100339240837751494542 * Progression.W P 10
      23 ∧
    Progression.G P 10 5 19 = 1174466250759604336441 / 22556954437173905638111 * Progression.W P
      10 23 ∧
    Progression.G P 10 6 18 = 2353066502043077371475 / 45113908874347811276222 * Progression.W P
      10 23 ∧
    Progression.G P 10 7 17 = 86984636649080312559641 / 1669214628350869017220214 *
      Progression.W P 10 23 ∧
    Progression.G P 10 8 16 = 87016182242432151023627 / 1669214628350869017220214 *
      Progression.W P 10 23 ∧
    Progression.G P 10 9 15 = 87016368324969850866263 / 1669214628350869017220214 *
      Progression.W P 10 23 ∧
    Progression.G P 10 10 14 = 2697454092263727750179249 / 51745653478876939533826634 *
      Progression.W P 10 23 ∧
    Progression.G P 10 11 13 = 78227947122599748658408975 / 1500623950887431246480972386 *
      Progression.W P 10 23 ∧
    Progression.G P 10 12 12 = 78227554150920602635901479 / 1500623950887431246480972386 *
      Progression.W P 10 23 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 22 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 21 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 20 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 19 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 18 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 17 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 16 (by decide) (by decide)
  have h9 := projected_G_second P (g := 10) (by decide) 9 15 (by decide) (by decide)
  have h10 := projected_G_second P (g := 10) (by decide) 10 14 (by decide) (by decide)
  have h11 := projected_G_second P (g := 10) (by decide) 11 13 (by decide) (by decide)
  have h12 := projected_G_second P (g := 10) (by decide) 12 12 (by decide) (by decide)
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
      2 * h10 + 2 * h11 + 1 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 4 * h8 + 4 * h9 +
      4 * h10 + 4 * h11 + 2 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 6 * h8 + 6 * h9 +
      6 * h10 + 6 * h11 + 3 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 8 * h8 + 8 * h9 +
      8 * h10 + 8 * h11 + 4 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 10 * h8 + 10 *
      h9 + 10 * h10 + 10 * h11 + 5 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 12 * h8 + 12 *
      h9 + 12 * h10 + 12 * h11 + 6 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 14 *
      h9 + 14 * h10 + 14 * h11 + 7 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 16 * h10 + 16 * h11 + 8 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 18 * h11 + 9 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 10 * h12) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 14 * h8 + 16 *
      h9 + 18 * h10 + 20 * h11 + 11 * h12) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
