import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Inverse

/-! Genus 8. Recover the initial values and the one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem origin_6 :
    normalized P 6 [0,0] 0 = 17766799797182396536514045519 / 54933221856801875558400000 * ρ ^ 17
      := by
  have h := low_zero_proj P (g := 6) (by decide)
  simp (disch := decide) only [F, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, low_pair_excess, low_K_vals, kernel_to_5, kernel_to_6, kernel_to_7,
    genus6_omega_0, genus6_omega_1, mul_zero, add_zero] at h
  linear_combination h

theorem genus7_bottom :
    Progression.W P 7 0 = 0 ∧
    Progression.W P 7 1 = 0 ∧
    Progression.W P 7 2 = 73417435893153207790485277186331 / 452210282325193039596748800000 * ρ
      ^ 17 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hq, hz, origin_6, low_q_one,
    low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6]
  ring

theorem low_q_genus7 :
    q P 7 0 = 72664200049508147989981672332691597 / 195467894535064691365694668800000 * ρ ^ 19 ∧
    q P 7 1 = 9977845604230034902272471137162743 / 5486818092212342213773885440000 * ρ ^ 18 ∧
    q P 7 2 = 29273131022704888872653678016119 / 3349705795001429922938880000 * ρ ^ 17 ∧
    q P 7 3 = 306649863116687658850169449147 / 7578519898193280368640000 * ρ ^ 16 ∧
    q P 7 4 = 879577245183096023222819011 / 4886942394668285952000 * ρ ^ 15 ∧
    q P 7 5 = 2269822500799241606627014633 / 2961783269495930880000 * ρ ^ 14 ∧
    q P 7 6 = 5526915868113864164745108119 / 1777069961697558528000 * ρ ^ 13 ∧
    q P 7 7 = 545420310325311358132187347 / 45565896453783552000 * ρ ^ 12 ∧
    q P 7 8 = 4712389600710034319008319 / 108490229651865600 * ρ ^ 11 ∧
    q P 7 9 = 1091773572279938905246507 / 7397061112627200 * ρ ^ 10 ∧
    q P 7 10 = 574251008659720573509737 / 1232843518771200 * ρ ^ 9 ∧
    q P 7 11 = 26451242013799026020219 / 19568944742400 * ρ ^ 8 ∧
    q P 7 12 = 19365228734085951439 / 5435817984 * ρ ^ 7 ∧
    q P 7 13 = 13520741841601158055 / 1610612736 * ρ ^ 6 ∧
    q P 7 14 = 4650817067469679575 / 268435456 * ρ ^ 5 ∧
    q P 7 15 = 1532525120154083575 / 50331648 * ρ ^ 4 ∧
    q P 7 16 = 1467768821108785195 / 33554432 * ρ ^ 3 ∧
    q P 7 17 = 1615933418020296375 / 33554432 * ρ ^ 2 ∧
    q P 7 18 = 1211837457156701375 / 33554432 * ρ ^ 1 ∧
    q P 7 19 = 464259929559050625 / 33554432 := by
  simp (disch := decide) only [q_from_W, recoverAt, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4, inverse_5, inverse_6,
    inverse_7, genus7_bottom, genus7_scale, mul_zero, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
