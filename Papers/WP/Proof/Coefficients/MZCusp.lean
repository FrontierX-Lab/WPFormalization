import Papers.WP.Proof.Coefficients.MZInsert

/-! Explicit bounds on every cusp insertion, including the closed input. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset

private theorem cusp_lower (P : PsiTheory) {g p : ℕ} (hs : Stable g p) :
    U P g (p+1) ≤ Real.pi ^ 2 * (complexity g p * U P g p) := by
  rw [positive_id P hs, insert_id P hs]
  apply sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [child_zero, mul_zero, mul_zero]
  apply mul_le_mul_of_nonneg_right _ (child_nonneg P hs i)
  by_cases he : i = 1
  · rw [he, kernel_one.1]
    linarith [piTheta_ge_one 0 hzero 1]
  exact (kernel_comparison _ (by omega)).1

private theorem cusp_upper (P : PsiTheory) {g p : ℕ} (hs : Stable g p) :
    7 * (Real.pi ^ 2 * (complexity g p * U P g p)) ≤
      8 * U P g (p+1) + Real.pi ^ 2 * (p * U P g p) := by
  rw [positive_id P hs, insert_id P hs]
  have h1 : 1 ∈ range (dimension g (p+1)+1) := by
    rw [mem_range]
    unfold Stable at hs
    unfold dimension
    omega
  rw [show Real.pi ^ 2 * (p * U P g p) = ∑ n ∈ range (dimension g (p+1)+1),
      if 1 = n then Real.pi ^ 2 * child P g p n else 0 by
    simp [sum_ite_eq, h1, child_one]]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp [child_zero]
  by_cases he : 1 = i
  · rw [← he, ite_eq_left rfl, kernel_one.1, ← kernel_one.2]
    exact le_of_eq (by ring)
  rw [ite_eq_right he, add_zero, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_comparison _ (by omega)).2
    (child_nonneg P hs i)

theorem cusp_bounds (P : PsiTheory) {g p : ℕ} (hg : 1 ≤ g) (hs : Stable g p) :
    7 * complexity g p * U P g p ≤ U P g (p+1) ∧
    U P g (p+1) ≤ 10 * complexity g p * U P g p := by
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; unfold Stable at hs; omega)
  have hlo := cusp_lower P hs
  have hup := cusp_upper P hs
  have h0 := u_nonneg P g (p+1) (by omega)
  have hU : 0 ≤ U P g p := by
    apply nonneg_of_mul_nonneg_right _ hh
    exact nonneg_of_mul_nonneg_right (h0.trans hlo) (by positivity)
  have hpi : 56 ≤ 6 * Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ 10 := by
    constructor <;> nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  have hp : (p : ℝ) ≤ complexity g p := by
    exact_mod_cast (show p ≤ complexity g p by unfold complexity; omega)
  have hcp := mul_le_mul_of_nonneg_right hp hU
  have ht := mul_nonneg hh.le hU
  constructor
  · linarith only [hup, mul_le_mul_of_nonneg_left hcp (sq_nonneg Real.pi),
      mul_le_mul_of_nonneg_right hpi.1 ht]
  · linarith only [hlo, mul_le_mul_of_nonneg_right hpi.2 ht]

end WP.Coefficients.MZ
