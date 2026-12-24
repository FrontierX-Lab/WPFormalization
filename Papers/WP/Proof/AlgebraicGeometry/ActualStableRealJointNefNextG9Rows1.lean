import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows0

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_9 :
    Progression.G P 9 2 7 = 30793942360450054121906482011917326779847 /
      1423736259007227810983622862357462472239160 * Progression.W P 9 8 ∧
    Progression.G P 9 3 6 = 4106357823936656964740541032590659480293 /
      142373625900722781098362286235746247223916 * Progression.W P 9 8 ∧
    Progression.G P 9 4 5 = 20093240161137578094813990694123225864899 /
      711868129503613905491811431178731236119580 * Progression.W P 9 8 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 7 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 6 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4) / 48

theorem genus9_row_10 :
    Progression.G P 9 2 8 = 8393869276451413590824686227812892538367 /
      361776046663479745654237710719251745091557 * Progression.W P 9 9 ∧
    Progression.G P 9 3 7 = 22387652062936281145613409986652240198269 /
      723552093326959491308475421438503490183114 * Progression.W P 9 9 ∧
    Progression.G P 9 4 6 = 21863924903196263358013818137947418587537 /
      723552093326959491308475421438503490183114 * Progression.W P 9 9 ∧
    Progression.G P 9 5 5 = 21916761652956370948268095504040078805709 /
      723552093326959491308475421438503490183114 * Progression.W P 9 9 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 8 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 7 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 6 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 5 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 1 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 3 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 4 * h5) / 48

theorem genus9_row_11 :
    Progression.G P 9 2 9 = 9187416423551995093045792628642626171 /
      371373313936380053009277899852579054264 * Progression.W P 9 10 ∧
    Progression.G P 9 3 8 = 7658351878889341964078498455103624956 /
      232108321210237533130798687407861908915 * Progression.W P 9 10 ∧
    Progression.G P 9 4 7 = 29844063255441183632121560546454257947 /
      928433284840950132523194749631447635660 * Progression.W P 9 10 ∧
    Progression.G P 9 5 6 = 14972649710824363582901831628380661411 /
      464216642420475066261597374815723817830 * Progression.W P 9 10 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 9 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 8 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 7 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
