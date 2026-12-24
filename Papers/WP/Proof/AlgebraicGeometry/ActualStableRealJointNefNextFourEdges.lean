import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourSeed

/-! The two marked boundary rows in genus one and genus two. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem edge1 :
    normalized P 1 [1,1] 0 = 3/8 ∧
    normalized P 1 [0,2] 0 = 5/8 ∧
    normalized P 1 [0,1] 0 = 1/4 * ρ ^ 1 ∧
    normalized P 1 [0,0] 0 = 1/16 * ρ ^ 2 := by
  have h11 := projected_one_mark P (g := 1) (by decide) 1
  have h20 := projected_zero_mark P (g := 1) (by decide) 1
  have h10 := projected_zero_mark P (g := 1) (by decide) 0
  have h00 := low_zero_proj P (g := 1) (by decide)
  simp (disch := decide) only [F,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Nat.reduceAdd,low_pair_excess,low_pair_swap,low_K_vals,low_q_one,mul_zero,add_zero]
    at h11 h20 h10 h00
  have v11 : normalized P 1 [1,1] 0 = 3/8 := by
    linear_combination h11
  have v20 : normalized P 1 [0,2] 0 = 5/8 := by
    linear_combination h20
  have v10 : normalized P 1 [0,1] 0 = 1/4 * ρ ^ 1 := by
    rw [v11] at h10
    linear_combination h10
  have v00 : normalized P 1 [0,0] 0 = 1/16 * ρ ^ 2 := by
    rw [v20,v10] at h00
    linear_combination h00
  exact ⟨v11,v20,v10,v00⟩

theorem edge2 :
    normalized P 2 [1,4] 0 = 945/128 ∧
    normalized P 2 [1,3] 0 = 203/32 * ρ ^ 1 ∧
    normalized P 2 [1,2] 0 = 181/64 * ρ ^ 2 ∧
    normalized P 2 [1,1] 0 = 7/8 * ρ ^ 3 ∧
    normalized P 2 [0,5] 0 = 1155/128 ∧
    normalized P 2 [0,4] 0 = 231/32 * ρ ^ 1 ∧
    normalized P 2 [0,3] 0 = 399/128 * ρ ^ 2 ∧
    normalized P 2 [0,2] 0 = 551/576 * ρ ^ 3 ∧
    normalized P 2 [0,1] 0 = 1085/4608 * ρ ^ 4 ∧
    normalized P 2 [0,0] 0 = 787/15360 * ρ ^ 5 := by
  have h41 := projected_one_mark P (g := 2) (by decide) 4
  have h31 := projected_one_mark P (g := 2) (by decide) 3
  have h21 := projected_one_mark P (g := 2) (by decide) 2
  have h11 := projected_one_mark P (g := 2) (by decide) 1
  have h50 := projected_zero_mark P (g := 2) (by decide) 4
  have h40 := projected_zero_mark P (g := 2) (by decide) 3
  have h30 := projected_zero_mark P (g := 2) (by decide) 2
  have h20 := projected_zero_mark P (g := 2) (by decide) 1
  have h10 := projected_zero_mark P (g := 2) (by decide) 0
  have h00 := low_zero_proj P (g := 2) (by decide)
  simp (disch := decide) only [F,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Nat.reduceAdd,low_pair_excess,low_pair_swap,low_K_vals,low_q_two,mul_zero,add_zero]
    at h41 h31 h21 h11 h50 h40 h30 h20 h10 h00
  have v41 : normalized P 2 [1,4] 0 = 945/128 := by
    linear_combination h41
  have v31 : normalized P 2 [1,3] 0 = 203/32 * ρ ^ 1 := by
    linear_combination h31
  have v21 : normalized P 2 [1,2] 0 = 181/64 * ρ ^ 2 := by
    linear_combination h21
  have v11 : normalized P 2 [1,1] 0 = 7/8 * ρ ^ 3 := by
    rw [v41,v31,v21] at h11
    linear_combination h11
  have v50 : normalized P 2 [0,5] 0 = 1155/128 := by
    linear_combination h50
  have v40 : normalized P 2 [0,4] 0 = 231/32 * ρ ^ 1 := by
    rw [v41] at h40
    linear_combination h40
  have v30 : normalized P 2 [0,3] 0 = 399/128 * ρ ^ 2 := by
    rw [v31] at h30
    linear_combination h30
  have v20 : normalized P 2 [0,2] 0 = 551/576 * ρ ^ 3 := by
    rw [v21] at h20
    linear_combination h20
  have v10 : normalized P 2 [0,1] 0 = 1085/4608 * ρ ^ 4 := by
    rw [v41,v31,v21,v11] at h10
    linear_combination h10
  have v00 : normalized P 2 [0,0] 0 = 787/15360 * ρ ^ 5 := by
    rw [v50,v40,v30,v20,v10] at h00
    linear_combination h00
  exact ⟨v41,v31,v21,v11,v50,v40,v30,v20,v10,v00⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
