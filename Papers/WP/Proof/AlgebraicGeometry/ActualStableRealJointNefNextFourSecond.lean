import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourDerivs

/-! Second derivatives from the marked Virasoro equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_raw_C :
    rawJetC P 1 1 = 13/16 * ρ ^ 2 ∧
    rawJetC P 1 2 = 5/2 * ρ ^ 1 ∧
    rawJetC P 1 3 = 35/8 ∧
    rawJetC P 2 1 = 75767/46080 * ρ ^ 5 ∧
    rawJetC P 2 2 = 30403/4608 * ρ ^ 4 ∧
    rawJetC P 2 3 = 539/24 * ρ ^ 3 ∧
    rawJetC P 2 4 = 7749/128 * ρ ^ 2 ∧
    rawJetC P 2 5 = 231/2 * ρ ^ 1 ∧
    rawJetC P 2 6 = 15015/128 := by
  have h11 := projected_two_mark P (g := 2) (by decide) 1
  have h12 := projected_two_mark P (g := 2) (by decide) 2
  have h13 := projected_two_mark P (g := 2) (by decide) 3
  have h21 := projected_two_mark P (g := 3) (by decide) 1
  have h22 := projected_two_mark P (g := 3) (by decide) 2
  have h23 := projected_two_mark P (g := 3) (by decide) 3
  have h24 := projected_two_mark P (g := 3) (by decide) 4
  have h25 := projected_two_mark P (g := 3) (by decide) 5
  have h26 := projected_two_mark P (g := 3) (by decide) 6
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [F,jetSeparating,rawJetB,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,low_pair_excess,low_pair_swap,low_K_vals,
    low_q_one,low_q_two,low_q_three,edge1,edge2,edge3,hz,mul_zero,zero_mul,add_zero,zero_add]
    at h11 h12 h13 h21 h22 h23 h24 h25 h26
  repeat' constructor
  · linear_combination -2 * h11
  · linear_combination -2 * h12
  · linear_combination -2 * h13
  · linear_combination -2 * h21
  · linear_combination -2 * h22
  · linear_combination -2 * h23
  · linear_combination -2 * h24
  · linear_combination -2 * h25
  · linear_combination -2 * h26

theorem four_input_C :
    projectedC P 1 2 = 1/8 * ρ ^ 2 ∧
    projectedC P 1 3 = 25/24 * ρ ^ 1 ∧
    projectedC P 1 4 = 35/8 ∧
    projectedC P 2 2 = 787/7680 * ρ ^ 5 ∧
    projectedC P 2 3 = 26309/27648 * ρ ^ 4 ∧
    projectedC P 2 4 = 22819/3840 * ρ ^ 3 ∧
    projectedC P 2 5 = 6643/256 * ρ ^ 2 ∧
    projectedC P 2 6 = 9779/128 * ρ ^ 1 ∧
    projectedC P 2 7 = 15015/128 := by
  simp (disch := decide) only [projectedC,F,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,rawJetC_excess,low_K_vals,four_raw_C,
    mul_zero,add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
