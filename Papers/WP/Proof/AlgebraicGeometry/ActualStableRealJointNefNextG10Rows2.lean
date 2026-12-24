import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Rows1

/-! Genus 10. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus10_row_12 :
    Progression.G P 10 2 10 = 6023331586182055942784748297097486427736554753 /
      269196657550564861202251464211902398398494090782 * Progression.W P 10 11 ∧
    Progression.G P 10 3 9 = 32235741651719493402645111645681549513081331199 /
      1076786630202259444809005856847609593593976363128 * Progression.W P 10 11 ∧
    Progression.G P 10 4 8 = 31472413789216314321976626329118605264654131403 /
      1076786630202259444809005856847609593593976363128 * Progression.W P 10 11 ∧
    Progression.G P 10 5 7 = 63118471490493265354427854442178270455182379999 /
      2153573260404518889618011713695219187187952726256 * Progression.W P 10 11 ∧
    Progression.G P 10 6 6 = 31574906071929673128369541764939955381889376017 /
      1076786630202259444809005856847609593593976363128 * Progression.W P 10 11 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

theorem genus10_row_13 :
    Progression.G P 10 2 11 = 51344360792828326328911477527785679704684198 /
      2178283267406813683876540726136156117519591159 * Progression.W P 10 12 ∧
    Progression.G P 10 3 10 = 5285705718173352687293356282022558605278886 /
      167560251338985667990503132779704316732276243 * Progression.W P 10 12 ∧
    Progression.G P 10 4 9 = 468759922007138054065638532590649409732117107 /
      15247982871847695787135785082953092822637138113 * Progression.W P 10 12 ∧
    Progression.G P 10 5 8 = 470220320422350635270398432244340991965547246 /
      15247982871847695787135785082953092822637138113 * Progression.W P 10 12 ∧
    Progression.G P 10 6 7 = 72375825469949272535282704047750503996177543 /
      2345843518745799351867043858915860434251867402 * Progression.W P 10 12 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, genus10_input_B, genus10_input_C,
    genus10_input_D, mul_zero, zero_mul, zero_add, add_zero, swap_G10, projected_G_one]
    at h2 h3 h4 h5 h6
  simp only [genus10_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

theorem genus10_row_14 :
    Progression.G P 10 2 12 = 8607049453544344951121238228028510278476797 /
      347221119486280584188022032927145667933035118 * Progression.W P 10 13 ∧
    Progression.G P 10 3 11 = 5760984230458533027444953283259127163037234 /
      173610559743140292094011016463572833966517559 * Progression.W P 10 13 ∧
    Progression.G P 10 4 10 = 11207927334794712886639621428422573703952589 /
      347221119486280584188022032927145667933035118 * Progression.W P 10 13 ∧
    Progression.G P 10 5 9 = 432570326452963698388279589857026850116784 /
      13354658441780022468770078189505602612809043 * Progression.W P 10 13 ∧
    Progression.G P 10 6 8 = 865623531711644690041653684297831312349571 /
      26709316883560044937540156379011205225618086 * Progression.W P 10 13 ∧
    Progression.G P 10 7 7 = 865517107918547011907333681720670377613077 /
      26709316883560044937540156379011205225618086 * Progression.W P 10 13 := by
  have h2 := projected_G_second P (g := 10) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 10) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 10) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 10) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 10) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 10) (by decide) 7 7 (by decide) (by decide)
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
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
