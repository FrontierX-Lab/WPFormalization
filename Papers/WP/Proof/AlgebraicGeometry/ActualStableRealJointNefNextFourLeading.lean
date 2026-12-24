import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourEdges

/-! Three lower one-point entries from the genus-two handle and split terms. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem low_q_three :
    q P 3 0 = 9292841/522547200 * ρ ^ 7 ∧
    q P 3 1 = 8497697/99532800 * ρ ^ 6 ∧
    q P 3 2 = 8983379/23224320 * ρ ^ 5 ∧
    q P 3 3 = 127189/82944 * ρ ^ 4 ∧
    q P 3 4 = 47209/9216 * ρ ^ 3 ∧
    q P 3 5 = 41591/3072 * ρ ^ 2 ∧
    q P 3 6 = 77077/3072 * ρ ^ 1 ∧
    q P 3 7 = 25025/1024 ∧
    normalized P 3 [2,2] 0 = 34885/768 * ρ ^ 4 ∧
    normalized P 3 [2,3] 0 = 600955/4608 * ρ ^ 3 ∧
    normalized P 3 [2,4] 0 = 150135/512 * ρ ^ 2 ∧
    normalized P 3 [2,5] 0 = 58905/128 * ρ ^ 1 ∧
    normalized P 3 [2,6] 0 = 385385/1024 ∧
    normalized P 3 [3,3] 0 = 300825/1024 * ρ ^ 2 ∧
    normalized P 3 [3,4] 0 = 117705/256 * ρ ^ 1 ∧
    normalized P 3 [3,5] 0 = 193655/512 ∧
    normalized P 3 [4,4] 0 = 191205/512 := by
  have h0 := W_eq P (g := 3) (k := 0) (by decide) (by decide)
  have h1 := W_eq P (g := 3) (k := 1) (by decide) (by decide)
  have h2 := W_eq P (g := 3) (k := 2) (by decide) (by decide)
  simp (disch := decide) only [Progression.W,F,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,low_K_vals,q_high,mul_zero,add_zero,three_input_3,
    three_input_4,three_input_5,three_input_6,three_input_7] at h0 h1 h2
  have ha : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  have hq (g i : ℕ) : normalized P g [i] 0 = q P g i := rfl
  norm_num [normalizedChildren,selected,Finset.sum_range_succ,edge2,ha,
    hq,low_q_one,low_q_two] at h0 h1 h2
  have v2 : q P 3 2 = 8983379/23224320 * ρ ^ 5 := by
    linear_combination h2
  have v1 : q P 3 1 = 8497697/99532800 * ρ ^ 6 := by
    rw [v2] at h1
    linear_combination h1
  have v0 : q P 3 0 = 9292841/522547200 * ρ ^ 7 := by
    rw [v1,v2] at h0
    linear_combination h0
  exact ⟨v0,v1,v2,three_input_3 P,three_input_4 P,three_input_5 P,three_input_6 P,
    three_input_7 P,three_input_22 P,three_input_23 P,three_input_24 P,three_input_25 P,
    three_input_26 P,three_input_33 P,three_input_34 P,three_input_35 P,three_input_44 P⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
