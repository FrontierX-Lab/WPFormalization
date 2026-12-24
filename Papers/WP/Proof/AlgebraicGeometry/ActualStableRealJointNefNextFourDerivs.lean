import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourThird

/-! First and third projected derivatives from the two boundary rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_input_B :
    projectedB P 1 2 = 1/24 * ρ ^ 1 ∧
    projectedB P 1 3 = 5/8 ∧
    projectedB P 2 2 = 29/3072 * ρ ^ 4 ∧
    projectedB P 2 3 = 1657/11520 * ρ ^ 3 ∧
    projectedB P 2 4 = 259/256 * ρ ^ 2 ∧
    projectedB P 2 5 = 539/128 * ρ ^ 1 ∧
    projectedB P 2 6 = 1155/128 ∧
    projectedB P 3 2 = 9292841/522547200 * ρ ^ 7 ∧
    projectedB P 3 3 = 1337287/4976640 * ρ ^ 6 ∧
    projectedB P 3 4 = 2979077/1451520 * ρ ^ 5 ∧
    projectedB P 3 5 = 37859299/3317760 * ρ ^ 4 ∧
    projectedB P 3 6 = 455939/9216 * ρ ^ 3 ∧
    projectedB P 3 7 = 496639/3072 * ρ ^ 2 ∧
    projectedB P 3 8 = 1106105/3072 * ρ ^ 1 ∧
    projectedB P 3 9 = 425425/1024 := by
  simp (disch := decide) only [projectedB,F,rawJetB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,low_pair_excess,low_pair_swap,low_K_vals,
    edge1,edge2,edge3,mul_zero,add_zero]
  repeat' constructor
  all_goals ring

theorem four_input_D :
    projectedD P 1 2 = 21/2 ∧
    projectedD P 2 2 = 1763/960 * ρ ^ 3 ∧
    projectedD P 2 3 = 787/64 * ρ ^ 2 ∧
    projectedD P 2 4 = 1743/32 * ρ ^ 1 ∧
    projectedD P 2 5 = 4095/32 ∧
    projectedD P 3 2 = 13863587/4147200 * ρ ^ 6 ∧
    projectedD P 3 3 = 24025943/967680 * ρ ^ 5 ∧
    projectedD P 3 4 = 38863109/276480 * ρ ^ 4 ∧
    projectedD P 3 5 = 595223/960 * ρ ^ 3 ∧
    projectedD P 3 6 = 131615/64 * ρ ^ 2 ∧
    projectedD P 3 7 = 1200199/256 * ρ ^ 1 ∧
    projectedD P 3 8 = 1426425/256 := by
  simp (disch := decide) only [projectedD,F,rawJetD_reduced,jetProduct,rawJetB,
    Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,
    low_pair_excess,low_pair_swap,low_K_vals,edge1,edge2,edge3,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
