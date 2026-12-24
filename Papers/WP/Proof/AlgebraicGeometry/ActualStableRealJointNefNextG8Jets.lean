import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Pairs2

/-! Genus 8. Evaluate the projected derivatives from lower genera. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_input_B :
    projectedB P 7 2 = 72664200049508147989981672332691597 / 195467894535064691365694668800000 *
      ρ ^ 19 ∧
    projectedB P 7 3 = 144312127924639157102301234031447 / 25979252330550862754611200000 * ρ ^
      18 ∧
    projectedB P 7 4 = 560812113829902722909984326163179 / 12561396731255362211020800000 * ρ ^
      17 ∧
    projectedB P 7 5 = 25896854735547451390257385165073 / 89564326069556949811200000 * ρ ^ 16 ∧
    projectedB P 7 6 = 9447298595571840492728420501 / 5712010591170723840000 * ρ ^ 15 ∧
    projectedB P 7 7 = 3213762127076984624980294429739 / 373184691956487290880000 * ρ ^ 14 ∧
    projectedB P 7 8 = 20032346378724824390988275759 / 484655444099334144000 * ρ ^ 13 ∧
    projectedB P 7 9 = 370165422251001791005249309 / 2014818550677504000 * ρ ^ 12 ∧
    projectedB P 7 10 = 414866278100156565331276031 / 548478383239987200 * ρ ^ 11 ∧
    projectedB P 7 11 = 85101415544345865271307219 / 29588244450508800 * ρ ^ 10 ∧
    projectedB P 7 12 = 4954321409943172200648209 / 493137407508480 * ρ ^ 9 ∧
    projectedB P 7 13 = 50067351370696592764117 / 1565515579392 * ρ ^ 8 ∧
    projectedB P 7 14 = 20954226596812974513347 / 228304355328 * ρ ^ 7 ∧
    projectedB P 7 15 = 318050736376706537569 / 1358954496 * ρ ^ 6 ∧
    projectedB P 7 16 = 209360861190671944105 / 402653184 * ρ ^ 5 ∧
    projectedB P 7 17 = 7097087176310748910865 / 7247757312 * ρ ^ 4 ∧
    projectedB P 7 18 = 151161325124719684775 / 100663296 * ρ ^ 3 ∧
    projectedB P 7 19 = 59018150737637466375 / 33554432 * ρ ^ 2 ∧
    projectedB P 7 20 = 46952154209405319875 / 33554432 * ρ ^ 1 ∧
    projectedB P 7 21 = 19034657111921075625 / 33554432 := by
  simp only [projectedB_from_Y, Nat.reduceSub, genus7_Y_0, genus7_Y_1, genus7_Y_2, and_self]

theorem genus8_input_D :
    projectedD P 7 2 = 1578749902015928620051124784582407 / 23328308215188529820467200000 * ρ ^
      18 ∧
    projectedD P 7 3 = 161105838437860174364176211897011 / 299080874553699100262400000 * ρ ^ 17 ∧
    projectedD P 7 4 = 95845508979159537859947418522271 / 27366877410142401331200000 * ρ ^ 16 ∧
    projectedD P 7 5 = 12883082601087440870447143573351 / 641411189300212531200000 * ρ ^ 15 ∧
    projectedD P 7 6 = 465457329414603599863511914079 / 4442674904243896320000 * ρ ^ 14 ∧
    projectedD P 7 7 = 101715399915161033685134000861 / 201939768374722560000 * ρ ^ 13 ∧
    projectedD P 7 8 = 83020329598101744956170942943 / 37022290868699136000 * ρ ^ 12 ∧
    projectedD P 7 9 = 370511719429862789205570419 / 40067414360064000 * ρ ^ 11 ∧
    projectedD P 7 10 = 191059353299583721299333619 / 5424511482593280 * ρ ^ 10 ∧
    projectedD P 7 11 = 139282486031726937935532653 / 1130106558873600 * ρ ^ 9 ∧
    projectedD P 7 12 = 89742819975413491159717 / 228304355328 * ρ ^ 8 ∧
    projectedD P 7 13 = 96012487827211104383 / 84934656 * ρ ^ 7 ∧
    projectedD P 7 14 = 5234801248431144822647 / 1811939328 * ρ ^ 6 ∧
    projectedD P 7 15 = 485777900202086839811 / 75497472 * ρ ^ 5 ∧
    projectedD P 7 16 = 7338821133925796388055 / 603979776 * ρ ^ 4 ∧
    projectedD P 7 17 = 78391460487944989385 / 4194304 * ρ ^ 3 ∧
    projectedD P 7 18 = 92127122695388405625 / 4194304 * ρ ^ 2 ∧
    projectedD P 7 19 = 147127542907490520375 / 8388608 * ρ ^ 1 ∧
    projectedD P 7 20 = 59889530913117530625 / 8388608 := by
  simp (disch := decide) only [D_of_projected, rawJetB, low_pair_excess, edge1, edge2,
    genus_three_origin, origin_4, origin_5, origin_6, genus7_Y_3, genus7_Y_4, genus7_Y_5,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd,
    projectedB_excess, four_input_B, five_input_B, genus6_input_B, genus7_input_B,
    genus8_input_B, mul_zero, zero_mul, zero_add, add_zero]
  repeat' constructor
  all_goals ring

theorem genus8_input_C :
    projectedC P 6 2 = 17766799797182396536514045519 / 27466610928400937779200000 * ρ ^ 17 ∧
    projectedC P 6 3 = 6970506197410623179746378515511 / 1108358535110767253913600000 * ρ ^ 16 ∧
    projectedC P 6 4 = 1030322757374373609725200057693 / 23090802814807651123200000 * ρ ^ 15 ∧
    projectedC P 6 5 = 2887549241799711252897437401 / 10764943037206364160000 * ρ ^ 14 ∧
    projectedC P 6 6 = 14428093420880807929157863171 / 9996018534548766720000 * ρ ^ 13 ∧
    projectedC P 6 7 = 15130134119920324007654227 / 2135901396271104000 * ρ ^ 12 ∧
    projectedC P 6 8 = 295486595077434945311109737 / 9255572717174784000 * ρ ^ 11 ∧
    projectedC P 6 9 = 26897972809777487473534553 / 203419180597248000 * ρ ^ 10 ∧
    projectedC P 6 10 = 485942018757664805253613 / 968662764748800 * ρ ^ 9 ∧
    projectedC P 6 11 = 39539886598357751879009 / 22830435532800 * ρ ^ 8 ∧
    projectedC P 6 12 = 614927802858748851637 / 114152177664 * ρ ^ 7 ∧
    projectedC P 6 13 = 40463803707411308909 / 2717908992 * ρ ^ 6 ∧
    projectedC P 6 14 = 4061440809290966353 / 113246208 * ρ ^ 5 ∧
    projectedC P 6 15 = 66400818195180392365 / 905969664 * ρ ^ 4 ∧
    projectedC P 6 16 = 3072602385936578495 / 25165824 * ρ ^ 3 ∧
    projectedC P 6 17 = 1304768497328371075 / 8388608 * ρ ^ 2 ∧
    projectedC P 6 18 = 565283919774949375 / 4194304 * ρ ^ 1 ∧
    projectedC P 6 19 = 249986115916411875 / 4194304 := by
  have he (i : ℕ) (hi : 2 ≤ i) :
      projectedC P 6 i = 4 * (Progression.W P 7 i + Progression.G P 7 (i - 1) 2) -
        ∑ t ∈ Finset.range 8,
          (q P t 0 * projectedB P (7 - t) i + projectedB P t i * q P (7 - t) 0) :=
    C_of_projected P (g := 7) (by decide) hi
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [he, swap_G7, projected_G_one, genus7_scale, genus7_bottom, hz,
    genus7_row_4, genus7_row_5, genus7_row_6, genus7_row_7, genus7_row_8, genus7_row_9,
    genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15,
    genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20, low_q_one,
    low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6, low_q_genus7,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
    projectedB_excess, four_input_B, five_input_B, genus6_input_B, genus7_input_B,
    genus8_input_B, mul_zero, zero_mul, zero_add, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
