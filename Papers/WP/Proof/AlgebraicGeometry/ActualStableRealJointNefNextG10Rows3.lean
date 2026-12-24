import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows2

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_15 :
    Progression.G P 10 2 13 = 147991360058768168137563934947929541667787 /
      5683175096304618516258664452764333224899398 * Progression.W P 10 14 ∧
    Progression.G P 10 3 12 = 2576207351579294583055365031126834559824787 /
      73881276251960040711362637885936331923692174 * Progression.W P 10 14 ∧
    Progression.G P 10 4 11 = 1250571235538222409291065834519801329128184 /
      36940638125980020355681318942968165961846087 * Progression.W P 10 14 ∧
    Progression.G P 10 5 10 = 1255380258250084808467380790308016564475872 /
      36940638125980020355681318942968165961846087 * Progression.W P 10 14 ∧
    Progression.G P 10 6 9 = 193255883250779809968354528983462525271347 /
      5683175096304618516258664452764333224899398 * Progression.W P 10 14 ∧
    Progression.G P 10 7 8 = 193234327853660828710062211791224088408011 /
      5683175096304618516258664452764333224899398 * Progression.W P 10 14 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 13 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 12 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 11 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 10 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 9 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7) / 48

theorem genus10_row_16 :
    Progression.G P 10 2 14 = 608719817374743084317168600760017660179 /
      22266775389489946190515582662779220218146 * Progression.W P 10 15 ∧
    Progression.G P 10 3 13 = 23646098253206781784831515464667531063057 /
      645736486295208439524951897220597386326234 * Progression.W P 10 15 ∧
    Progression.G P 10 4 12 = 297833598460067417223614579233499743860639 /
      8394574321837709713824374663867766022241042 * Progression.W P 10 15 ∧
    Progression.G P 10 5 11 = 149549607432480211326684132845661654487473 /
      4197287160918854856912187331933883011120521 * Progression.W P 10 15 ∧
    Progression.G P 10 6 10 = 23023522532211138062602461110688155887857 /
      645736486295208439524951897220597386326234 * Progression.W P 10 15 ∧
    Progression.G P 10 7 9 = 23020388082169741512238199726619529022787 /
      645736486295208439524951897220597386326234 * Progression.W P 10 15 ∧
    Progression.G P 10 8 8 = 23021691937134244749026369015343352635417 /
      645736486295208439524951897220597386326234 * Progression.W P 10 15 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 14 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 13 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 12 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 11 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 10 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 9 (by decide) (by decide)
  have h8 := projected_G_second P (g := 10) (by decide) 8 8 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6 h7 h8
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 2 * h7 + 1 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 4 * h7 + 2 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 6 * h7 + 3 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 8 * h7 + 4 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 10 * h7 + 5 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 6 * h8) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 12 * h7 + 7 * h8) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
