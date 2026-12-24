import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Jets

/-! Genus 6. Evaluate the one-point denominators by genus splitting. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_scale :
    Progression.W P 6 3 = 257154824015462080826309 / 3332006178182922240000 * ρ ^ 13 ∧
    Progression.W P 6 4 = 45564005315729803344797 / 85436055850844160000 * ρ ^ 12 ∧
    Progression.W P 6 5 = 2665087405401782130797 / 854360558508441600 * ρ ^ 11 ∧
    Progression.W P 6 6 = 5742080240187483681637 / 355983566045184000 * ρ ^ 10 ∧
    Progression.W P 6 7 = 126893181384110689519 / 1695159838310400 * ρ ^ 9 ∧
    Progression.W P 6 8 = 192664624387079903041 / 616421759385600 * ρ ^ 8 ∧
    Progression.W P 6 9 = 10003502681146297627 / 8561413324800 * ρ ^ 7 ∧
    Progression.W P 6 10 = 63088588082246801 / 16307453952 * ρ ^ 6 ∧
    Progression.W P 6 11 = 454593157332478561 / 40768634880 * ρ ^ 5 ∧
    Progression.W P 6 12 = 9262823973945035 / 339738624 * ρ ^ 4 ∧
    Progression.W P 6 13 = 85542321069205 / 1572864 * ρ ^ 3 ∧
    Progression.W P 6 14 = 1045378423514425 / 12582912 * ρ ^ 2 ∧
    Progression.W P 6 15 = 181340109825875 / 2097152 * ρ ^ 1 ∧
    Progression.W P 6 16 = 193039471750125 / 4194304 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 6) (m := 13) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 6) (m := 12) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 6) (m := 11) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 6) (m := 10) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 6) (m := 9) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 6) (m := 8) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 6) (m := 7) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 6) (m := 6) (t := 8) (by decide) (by decide)
  have h11 := rawChild_shell P (g := 6) (m := 5) (t := 9) (by decide) (by decide)
  have h12 := rawChild_shell P (g := 6) (m := 4) (t := 10) (by decide) (by decide)
  have h13 := rawChild_shell P (g := 6) (m := 3) (t := 11) (by decide) (by decide)
  have h14 := rawChild_shell P (g := 6) (m := 2) (t := 12) (by decide) (by decide)
  have h15 := rawChild_shell P (g := 6) (m := 1) (t := 13) (by decide) (by decide)
  have h16 := rawChild_shell P (g := 6) (m := 0) (t := 14) (by decide) (by decide)
  simp (disch := decide) only [rawChild, markedPair, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hq, hz, q_high,
    low_pair_swap, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five, five_omega_0,
    five_omega_1, five_omega_2, five_omega_3, five_omega_4, five_omega_5, mul_zero, zero_mul,
    zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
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
  · linear_combination h14 / 2
  · linear_combination h15 / 2
  · linear_combination h16 / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
