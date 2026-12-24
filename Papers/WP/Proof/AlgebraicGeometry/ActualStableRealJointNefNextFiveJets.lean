import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFivePairs

/-! Projected derivatives needed by the genus-five difference equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem five_input_B :
    projectedB P 4 2 = 92480712720869/1011316948992000 * ρ ^ 10 ∧
    projectedB P 4 3 = 231834121677449/168552824832000 * ρ ^ 9 ∧
    projectedB P 4 4 = 5770081176611/535088332800 * ρ ^ 8 ∧
    projectedB P 4 5 = 868957265783/13377208320 * ρ ^ 7 ∧
    projectedB P 4 6 = 292266956761/891813888 * ρ ^ 6 ∧
    projectedB P 4 7 = 347305427131/247726080 * ρ ^ 5 ∧
    projectedB P 4 8 = 534007786169/106168320 * ρ ^ 4 ∧
    projectedB P 4 9 = 8655227867/589824 * ρ ^ 3 ∧
    projectedB P 4 10 = 2151899321/65536 * ρ ^ 2 ∧
    projectedB P 4 11 = 4945225285/98304 * ρ ^ 1 ∧
    projectedB P 4 12 = 1301375075/32768 := by
  simp only [projectedB_from_Y,Nat.reduceSub,four_Y_0,and_self]

theorem five_input_D :
    projectedD P 4 2 = 34014655821313/2006581248000 * ρ ^ 9 ∧
    projectedD P 4 3 = 1938116847719/14863564800 * ρ ^ 8 ∧
    projectedD P 4 4 = 884245655677/1114767360 * ρ ^ 7 ∧
    projectedD P 4 5 = 1498800985123/371589120 * ρ ^ 6 ∧
    projectedD P 4 6 = 153594867301/8847360 * ρ ^ 5 ∧
    projectedD P 4 7 = 555038778151/8847360 * ρ ^ 4 ∧
    projectedD P 4 8 = 9070225021/49152 * ρ ^ 3 ∧
    projectedD P 4 9 = 6831661837/16384 * ρ ^ 2 ∧
    projectedD P 4 10 = 5297647355/8192 * ρ ^ 1 ∧
    projectedD P 4 11 = 4243614375/8192 := by
  simp (disch := decide) only [projectedD_from_Y,five_input_B,four_Y_1,
    jetProduct,genus_three_origin,F,
    rawJetB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceSub,Nat.reduceAdd,
    low_pair_excess,low_pair_swap,low_K_vals,
    edge1,edge2,edge3,
    mul_zero,zero_mul,zero_add,
    add_zero]
  repeat' constructor
  all_goals ring

theorem five_input_C :
    projectedC P 3 2 = 2800144027/8360755200 * ρ ^ 8 ∧
    projectedC P 3 3 = 266782289/83607552 * ρ ^ 7 ∧
    projectedC P 3 4 = 426414343/19906560 * ρ ^ 6 ∧
    projectedC P 3 5 = 82171843/725760 * ρ ^ 5 ∧
    projectedC P 3 6 = 325253093/663552 * ρ ^ 4 ∧
    projectedC P 3 7 = 15752165/9216 * ρ ^ 3 ∧
    projectedC P 3 8 = 7000565/1536 * ρ ^ 2 ∧
    projectedC P 3 9 = 25610585/3072 * ρ ^ 1 ∧
    projectedC P 3 10 = 8083075/1024 := by
  have he (i : ℕ) (hi : 2 ≤ i) :
      projectedC P 3 i = 4 * (Progression.W P 4 i + Progression.G P 4 (i - 1) 2) -
        F 4 (jetSeparating P 4) (i - 1) :=
    projectedC_from_G P (g := 4) (by decide) hi
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [he,jetSeparating,swap_G4,
    projected_G_one,four_row_4,four_row_5,
    four_row_6,four_row_7,four_row_8,
    four_row_9,four_row_10,four_row_11,
    four_scale,four_bottom,hz,
    low_q_one,low_q_two,low_q_three,
    F,rawJetB,Finset.sum_range_succ,
    Finset.range_zero,Finset.sum_empty,Nat.reduceSub,
    Nat.reduceAdd,low_pair_excess,low_pair_swap,
    low_K_vals,edge1,edge2,
    edge3,mul_zero,zero_mul,
    zero_add,add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
