import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextFourLeading

/-! The two boundary rows in genus three from mark projection. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem edge3 :
    normalized P 3 [1,7] 0 = 375375/1024 ∧
    normalized P 3 [1,6] 0 = 231231/512 * ρ ^ 1 ∧
    normalized P 3 [1,5] 0 = 148335/512 * ρ ^ 2 ∧
    normalized P 3 [1,4] 0 = 33053/256 * ρ ^ 3 ∧
    normalized P 3 [1,3] 0 = 554515/12288 * ρ ^ 4 ∧
    normalized P 3 [1,2] 0 = 2428117/184320 * ρ ^ 5 ∧
    normalized P 3 [1,1] 0 = 18444319/5529600 * ρ ^ 6 ∧
    normalized P 3 [0,8] 0 = 425425/1024 ∧
    normalized P 3 [0,7] 0 = 255255/512 * ρ ^ 1 ∧
    normalized P 3 [0,6] 0 = 643071/2048 * ρ ^ 2 ∧
    normalized P 3 [0,5] 0 = 212245/1536 * ρ ^ 3 ∧
    normalized P 3 [0,4] 0 = 195697/4096 * ρ ^ 4 ∧
    normalized P 3 [0,3] 0 = 113451/8192 * ρ ^ 5 ∧
    normalized P 3 [0,2] 0 = 5803333/1658880 * ρ ^ 6 ∧
    normalized P 3 [0,1] 0 = 20444023/25804800 * ρ ^ 7 := by
  have h71 := projected_one_mark P (g := 3) (by decide) 7
  have h61 := projected_one_mark P (g := 3) (by decide) 6
  have h51 := projected_one_mark P (g := 3) (by decide) 5
  have h41 := projected_one_mark P (g := 3) (by decide) 4
  have h31 := projected_one_mark P (g := 3) (by decide) 3
  have h21 := projected_one_mark P (g := 3) (by decide) 2
  have h11 := projected_one_mark P (g := 3) (by decide) 1
  have h80 := projected_zero_mark P (g := 3) (by decide) 7
  have h70 := projected_zero_mark P (g := 3) (by decide) 6
  have h60 := projected_zero_mark P (g := 3) (by decide) 5
  have h50 := projected_zero_mark P (g := 3) (by decide) 4
  have h40 := projected_zero_mark P (g := 3) (by decide) 3
  have h30 := projected_zero_mark P (g := 3) (by decide) 2
  have h20 := projected_zero_mark P (g := 3) (by decide) 1
  have h10 := projected_zero_mark P (g := 3) (by decide) 0
  simp (disch := decide) only [F,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Nat.reduceAdd,low_pair_excess,low_pair_swap,low_K_vals,low_q_three,mul_zero,add_zero]
    at h71 h61 h51 h41 h31 h21 h11 h80 h70 h60 h50 h40 h30 h20 h10
  have v71 : normalized P 3 [1,7] 0 = 375375/1024 := by
    linear_combination h71
  have v61 : normalized P 3 [1,6] 0 = 231231/512 * ρ ^ 1 := by
    linear_combination h61
  have v51 : normalized P 3 [1,5] 0 = 148335/512 * ρ ^ 2 := by
    linear_combination h51
  have v41 : normalized P 3 [1,4] 0 = 33053/256 * ρ ^ 3 := by
    linear_combination h41
  have v31 : normalized P 3 [1,3] 0 = 554515/12288 * ρ ^ 4 := by
    linear_combination h31
  have v21 : normalized P 3 [1,2] 0 = 2428117/184320 * ρ ^ 5 := by
    linear_combination h21
  have v11 : normalized P 3 [1,1] 0 = 18444319/5529600 * ρ ^ 6 := by
    rw [v71,v61,v51,v41,v31,v21] at h11
    linear_combination h11
  have v80 : normalized P 3 [0,8] 0 = 425425/1024 := by
    linear_combination h80
  have v70 : normalized P 3 [0,7] 0 = 255255/512 * ρ ^ 1 := by
    rw [v71] at h70
    linear_combination h70
  have v60 : normalized P 3 [0,6] 0 = 643071/2048 * ρ ^ 2 := by
    rw [v61] at h60
    linear_combination h60
  have v50 : normalized P 3 [0,5] 0 = 212245/1536 * ρ ^ 3 := by
    rw [v51] at h50
    linear_combination h50
  have v40 : normalized P 3 [0,4] 0 = 195697/4096 * ρ ^ 4 := by
    rw [v41] at h40
    linear_combination h40
  have v30 : normalized P 3 [0,3] 0 = 113451/8192 * ρ ^ 5 := by
    rw [v31] at h30
    linear_combination h30
  have v20 : normalized P 3 [0,2] 0 = 5803333/1658880 * ρ ^ 6 := by
    rw [v21] at h20
    linear_combination h20
  have v10 : normalized P 3 [0,1] 0 = 20444023/25804800 * ρ ^ 7 := by
    rw [v71,v61,v51,v41,v31,v21,v11] at h10
    linear_combination h10
  exact ⟨v71,v61,v51,v41,v31,v21,v11,v80,v70,v60,v50,v40,v30,v20,v10⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
