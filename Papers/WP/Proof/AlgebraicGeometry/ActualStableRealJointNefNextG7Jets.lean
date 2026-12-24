import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Pairs1

/-! Genus 7. Evaluate the projected derivatives from lower genera. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_input_B :
    projectedB P 6 2 = 16743767457903956471925072707 / 1108358535110767253913600000 * ρ ^ 16 ∧
    projectedB P 6 3 = 5220385425746943746966937347 / 23090802814807651123200000 * ρ ^ 15 ∧
    projectedB P 6 4 = 253057776798418500592474031 / 139944259483682734080000 * ρ ^ 14 ∧
    projectedB P 6 5 = 57726093729055724801411281 / 4998009267274383360000 * ρ ^ 13 ∧
    projectedB P 6 6 = 1102948467190961348806973 / 17087211170168832000 * ρ ^ 12 ∧
    projectedB P 6 7 = 1001437265745907666812067 / 3085190905724928000 * ρ ^ 11 ∧
    projectedB P 6 8 = 14371866247019351628071 / 9686627647488000 * ρ ^ 10 ∧
    projectedB P 6 9 = 558133120556417727193 / 90408524709888 * ρ ^ 9 ∧
    projectedB P 6 10 = 1595276392773132579019 / 68491306598400 * ρ ^ 8 ∧
    projectedB P 6 11 = 11275655968190581861 / 142690222080 * ρ ^ 7 ∧
    projectedB P 6 12 = 431251850703281633 / 1811939328 * ρ ^ 6 ∧
    projectedB P 6 13 = 282986665053959107 / 452984832 * ρ ^ 5 ∧
    projectedB P 6 14 = 1260670392883654285 / 905969664 * ρ ^ 4 ∧
    projectedB P 6 15 = 63623371892775695 / 25165824 * ρ ^ 3 ∧
    projectedB P 6 16 = 29492587207358275 / 8388608 * ρ ^ 2 ∧
    projectedB P 6 17 = 13963188456592375 / 4194304 * ρ ^ 1 ∧
    projectedB P 6 18 = 6756381511254375 / 4194304 := by
  simp only [projectedB_from_Y, Nat.reduceSub, genus6_Y_0, genus6_Y_1, and_self]

theorem genus7_input_D :
    projectedD P 6 2 = 5313718270304307394625516473 / 1924233567900637593600000 * ρ ^ 15 ∧
    projectedD P 6 3 = 50923601245509703008883877 / 2332404324728045568000 * ρ ^ 14 ∧
    projectedD P 6 4 = 14591978216185575172786151 / 104125193068216320000 * ρ ^ 13 ∧
    projectedD P 6 5 = 1119010844790752585045123 / 1423934264180736000 * ρ ^ 12 ∧
    projectedD P 6 6 = 14145275529010419468839 / 3570822807552000 * ρ ^ 11 ∧
    projectedD P 6 7 = 102551396202508271761843 / 5650532794368000 * ρ ^ 10 ∧
    projectedD P 6 8 = 2036677102720938524581 / 26907299020800 * ρ ^ 9 ∧
    projectedD P 6 9 = 1633942224254927758501 / 5707608883200 * ρ ^ 8 ∧
    projectedD P 6 10 = 23158603103445572221 / 23781703680 * ρ ^ 7 ∧
    projectedD P 6 11 = 444139166462329823 / 150994944 * ρ ^ 6 ∧
    projectedD P 6 12 = 146186493070881019 / 18874368 * ρ ^ 5 ∧
    projectedD P 6 13 = 1307133737014349075 / 75497472 * ρ ^ 4 ∧
    projectedD P 6 14 = 66233243092821805 / 2097152 * ρ ^ 3 ∧
    projectedD P 6 15 = 92525298752161275 / 2097152 * ρ ^ 2 ∧
    projectedD P 6 16 = 44030548601914875 / 1048576 * ρ ^ 1 ∧
    projectedD P 6 17 = 21427381364263875 / 1048576 := by
  simp (disch := decide) only [D_of_projected, rawJetB, low_pair_excess, edge1, edge2,
    genus_three_origin, origin_4, origin_5, genus6_Y_2, genus6_Y_3, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd, projectedB_excess,
    four_input_B, five_input_B, genus6_input_B, genus7_input_B, mul_zero, zero_mul, zero_add,
    add_zero]
  repeat' constructor
  all_goals ring

theorem genus7_input_C :
    projectedC P 5 2 = 158075460169843246549 / 4958342527057920000 * ρ ^ 14 ∧
    projectedC P 5 3 = 918839165110258108303 / 2975005516234752000 * ρ ^ 13 ∧
    projectedC P 5 4 = 386188096929134424787 / 177991783022592000 * ρ ^ 12 ∧
    projectedC P 5 5 = 10813256040682427963 / 847579919155200 * ρ ^ 11 ∧
    projectedC P 5 6 = 638215537162238039 / 9631589990400 * ρ ^ 10 ∧
    projectedC P 5 7 = 43619080678299994603 / 141263319859200 * ρ ^ 9 ∧
    projectedC P 5 8 = 158328742262896709 / 122305904640 * ρ ^ 8 ∧
    projectedC P 5 9 = 1547994325121051 / 318504960 * ρ ^ 7 ∧
    projectedC P 5 10 = 13731069522795941 / 849346560 * ρ ^ 6 ∧
    projectedC P 5 11 = 2651926703257793 / 56623104 * ρ ^ 5 ∧
    projectedC P 5 12 = 2173839079754069 / 18874368 * ρ ^ 4 ∧
    projectedC P 5 13 = 30309211407475 / 131072 * ρ ^ 3 ∧
    projectedC P 5 14 = 93290187715725 / 262144 * ρ ^ 2 ∧
    projectedC P 5 15 = 97934981269125 / 262144 * ρ ^ 1 ∧
    projectedC P 5 16 = 52647128659125 / 262144 := by
  have he (i : ℕ) (hi : 2 ≤ i) :
      projectedC P 5 i = 4 * (Progression.W P 6 i + Progression.G P 6 (i - 1) 2) -
        ∑ t ∈ Finset.range 7,
          (q P t 0 * projectedB P (6 - t) i + projectedB P t i * q P (6 - t) 0) :=
    C_of_projected P (g := 6) (by decide) hi
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [he, swap_G6, projected_G_one, genus6_scale, genus6_bottom, hz,
    genus6_row_4, genus6_row_5, genus6_row_6, genus6_row_7, genus6_row_8, genus6_row_9,
    genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15,
    genus6_row_16, genus6_row_17, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five,
    low_q_genus6, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
    projectedB_excess, four_input_B, five_input_B, genus6_input_B, genus7_input_B, mul_zero,
    zero_mul, zero_add, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
