import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG6Inverse

/-! Genus 6. Recover the initial values and the one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem origin_4 :
    normalized P 4 [0,0] 0 = 909612310986473 / 741632429260800 * ρ ^ 11 := by
  have h := low_zero_proj P (g := 4) (by decide)
  simp (disch := decide) only [F, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, low_pair_excess, low_K_vals, kernel_to_5, four_omega_0, mul_zero, add_zero]
    at h
  linear_combination h

theorem five_bottom :
    Progression.W P 5 0 = 0 ∧
    Progression.W P 5 1 = 0 ∧
    Progression.W P 5 2 = 164792325791633179 / 266987674533888000 * ρ ^ 11 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hq, hz, origin_4, low_q_one,
    low_q_two, low_q_three, low_q_four]
  ring

theorem low_q_five :
    q P 5 0 = 21185241498983729441 / 23138931792936960000 * ρ ^ 13 ∧
    q P 5 1 = 881728936440038779 / 197768647802880000 * ρ ^ 12 ∧
    q P 5 2 = 626693680890100121 / 29665297170432000 * ρ ^ 11 ∧
    q P 5 3 = 202087901261599 / 2140353331200 * ρ ^ 10 ∧
    q P 5 4 = 62028372646367 / 156959244288 * ρ ^ 9 ∧
    q P 5 5 = 78198543915863 / 50960793600 * ρ ^ 8 ∧
    q P 5 6 = 257625160013 / 47185920 * ρ ^ 7 ∧
    q P 5 7 = 551315714729 / 31457280 * ρ ^ 6 ∧
    q P 5 8 = 469249507961 / 9437184 * ρ ^ 5 ∧
    q P 5 9 = 286013654693 / 2359296 * ρ ^ 4 ∧
    q P 5 10 = 95875292513 / 393216 * ρ ^ 3 ∧
    q P 5 11 = 149122710737 / 393216 * ρ ^ 2 ∧
    q P 5 12 = 318836893375 / 786432 * ρ ^ 1 ∧
    q P 5 13 = 58561878375 / 262144 := by
  simp (disch := decide) only [q_from_W, recoverAt, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4, inverse_5,
    five_bottom, five_scale, mul_zero, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
