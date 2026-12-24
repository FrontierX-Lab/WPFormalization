import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFiveJets

/-! The genus-five one-point denominators. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem five_scale :
    Progression.W P 5 3 = 1365222402821009/231158159769600 * ρ ^ 10 ∧
    Progression.W P 5 4 = 213846862690249/5350883328000 * ρ ^ 9 ∧
    Progression.W P 5 5 = 2889186494515261/12842119987200 * ρ ^ 8 ∧
    Progression.W P 5 6 = 292508961274363/267544166400 * ρ ^ 7 ∧
    Progression.W P 5 7 = 7850831380669/1698693120 * ρ ^ 6 ∧
    Progression.W P 5 8 = 21476386423973/1274019840 * ρ ^ 5 ∧
    Progression.W P 5 9 = 14711109568103/283115520 * ρ ^ 4 ∧
    Progression.W P 5 10 = 102684474893/786432 * ρ ^ 3 ∧
    Progression.W P 5 11 = 1186935869119/4718592 * ρ ^ 2 ∧
    Progression.W P 5 12 = 32534376875/98304 * ρ ^ 1 ∧
    Progression.W P 5 13 = 58561878375/262144 := by
  have hq (g i : ℕ) : normalized P g [i] 0 = q P g i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 5) (m := 10) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 5) (m := 9) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 5) (m := 8) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 5) (m := 7) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 5) (m := 6) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 5) (m := 5) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 5) (m := 4) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 5) (m := 3) (t := 8) (by decide) (by decide)
  have h11 := rawChild_shell P (g := 5) (m := 2) (t := 9) (by decide) (by decide)
  have h12 := rawChild_shell P (g := 5) (m := 1) (t := 10) (by decide) (by decide)
  have h13 := rawChild_shell P (g := 5) (m := 0) (t := 11) (by decide) (by decide)
  simp (disch := decide) only [rawChild,Nat.reduceMul,markedPair,Finset.sum_range_succ,
    Finset.range_zero,Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,hq,hz,q_high,low_pair_swap,
    low_q_one,low_q_two,low_q_three,low_q_four,
    four_omega_0,four_omega_1,four_omega_2,four_omega_3,mul_zero,zero_mul,add_zero,zero_add]
    at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  simp (disch := decide) only [W_eq]
  repeat' constructor
  · linear_combination h3 / 2
  · linear_combination h4 / 2
  · linear_combination h5 / 2
  · linear_combination h6 / 2
  · linear_combination h7 / 2
  · linear_combination h8 / 2
  · linear_combination h9 / 2
  · linear_combination h10 / 2
  · linear_combination h11 / 2
  · linear_combination h12 / 2
  · linear_combination h13 / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
