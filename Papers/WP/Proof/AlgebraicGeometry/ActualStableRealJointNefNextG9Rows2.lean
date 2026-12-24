import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Rows1

/-! Genus 9. Solve the finite projected second differences on each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

theorem genus9_row_12 :
    Progression.G P 9 2 10 = 1165906657254757051816738179359335277 /
      44366527121996190137291382404588949373 * Progression.W P 9 11 ∧
    Progression.G P 9 3 9 = 3110298453667706216937926498255218583 /
      88733054243992380274582764809177898746 * Progression.W P 9 11 ∧
    Progression.G P 9 4 8 = 15115294830537239646991032873567505239 /
      443665271219961901372913824045889493730 * Progression.W P 9 11 ∧
    Progression.G P 9 5 7 = 178500872961836596233693527275427431 /
      5219591426117198839681339106422229338 * Progression.W P 9 11 ∧
    Progression.G P 9 6 6 = 15182603442428655669303456310608923893 /
      443665271219961901372913824045889493730 * Progression.W P 9 11 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 10 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 9 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 8 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 7 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 6 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 1 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 3 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 5 * h6) / 48

theorem genus9_row_13 :
    Progression.G P 9 2 11 = 20426775150464126541876270160117439 /
      733482667786845045488231236164682120 * Progression.W P 9 12 ∧
    Progression.G P 9 3 10 = 74936932315388610437156653136290799 /
      2017077336413823875092635899452875830 * Progression.W P 9 12 ∧
    Progression.G P 9 4 9 = 5086078008848182792029969643925733699 /
      141195413548967671256484512961701308100 * Progression.W P 9 12 ∧
    Progression.G P 9 5 8 = 92875737218500132980432114960483923 /
      2567189337253957659208809326576387420 * Progression.W P 9 12 ∧
    Progression.G P 9 6 7 = 23232961436137080729756788106002093 /
      641797334313489414802202331644096855 * Progression.W P 9 12 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 11 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 10 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 9 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 8 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6) / 48

theorem genus9_row_14 :
    Progression.G P 9 2 12 = 6016750445155529609229466502573989 /
      204163039889907591558062627435062127 * Progression.W P 9 13 ∧
    Progression.G P 9 3 11 = 16055571852257179618999668848242547 /
      408326079779815183116125254870124254 * Progression.W P 9 13 ∧
    Progression.G P 9 4 10 = 854022186271514264450528908576438599 /
      22457934387889835071386889017856833970 * Progression.W P 9 13 ∧
    Progression.G P 9 5 9 = 78018899662629348112297635511063917 /
      2041630398899075915580626274350621270 * Progression.W P 9 13 ∧
    Progression.G P 9 6 8 = 316098405773352556601305255635451 /
      8265710117000307350528851313160410 * Progression.W P 9 13 ∧
    Progression.G P 9 7 7 = 6004572160010619314527006930780027 /
      157048492223005839660048174950047790 * Progression.W P 9 13 := by
  have h2 := projected_G_second P (g := 9) (by decide) 2 12 (by decide) (by decide)
  have h3 := projected_G_second P (g := 9) (by decide) 3 11 (by decide) (by decide)
  have h4 := projected_G_second P (g := 9) (by decide) 4 10 (by decide) (by decide)
  have h5 := projected_G_second P (g := 9) (by decide) 5 9 (by decide) (by decide)
  have h6 := projected_G_second P (g := 9) (by decide) 6 8 (by decide) (by decide)
  have h7 := projected_G_second P (g := 9) (by decide) 7 7 (by decide) (by decide)
  simp (disch := decide) only [jetCC, jetDB, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceAdd, Nat.reduceSub, projectedC_excess, projectedB_excess,
    projectedD_excess, four_input_B, four_input_C, four_input_D, five_input_B, five_input_C,
    five_input_D, genus6_input_B, genus6_input_C, genus6_input_D, genus7_input_B,
    genus7_input_C, genus7_input_D, genus8_input_B, genus8_input_C, genus8_input_D,
    genus9_input_B, genus9_input_C, genus9_input_D, mul_zero, zero_mul, zero_add, add_zero,
    swap_G9, projected_G_one] at h2 h3 h4 h5 h6 h7
  simp only [genus9_scale]
  repeat' constructor
  · linear_combination -(2 * h2 + 2 * h3 + 2 * h4 + 2 * h5 + 2 * h6 + 1 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 4 * h4 + 4 * h5 + 4 * h6 + 2 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 6 * h5 + 6 * h6 + 3 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 8 * h6 + 4 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 5 * h7) / 48
  · linear_combination -(2 * h2 + 4 * h3 + 6 * h4 + 8 * h5 + 10 * h6 + 6 * h7) / 48

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
