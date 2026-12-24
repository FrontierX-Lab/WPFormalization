import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourSecond

/-! The one-point denominators for the fourth genus from lower-genus rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem four_scale :
    Progression.W P 4 3 = 26702658629/33443020800 * ρ ^ 7 ∧
    Progression.W P 4 4 = 57918749183/11147673600 * ρ ^ 6 ∧
    Progression.W P 4 5 = 30263232623/1114767360 * ρ ^ 5 ∧
    Progression.W P 4 6 = 1540346093/13271040 * ρ ^ 4 ∧
    Progression.W P 4 7 = 817245/2048 * ρ ^ 3 ∧
    Progression.W P 4 8 = 154366069/147456 * ρ ^ 2 ∧
    Progression.W P 4 9 = 30715685/16384 * ρ ^ 1 ∧
    Progression.W P 4 10 = 56581525/32768 := by
  have hq (g i : ℕ) : normalized P g [i] 0 = q P g i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 4) (m := 7) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 4) (m := 6) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 4) (m := 5) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 4) (m := 4) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 4) (m := 3) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 4) (m := 2) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 4) (m := 1) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 4) (m := 0) (t := 8) (by decide) (by decide)
  simp (disch := decide) only [rawChild,Nat.reduceMul,markedPair,
    Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,Nat.reduceSub,hq,hz,q_high,low_pair_swap,
    low_q_one,low_q_two,low_q_three,edge3,mul_zero,zero_mul,add_zero,zero_add]
    at h3 h4 h5 h6 h7 h8 h9 h10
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

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
