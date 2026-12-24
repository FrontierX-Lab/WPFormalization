import Papers.WP.Proof.Coefficients.MZKernel

/-! Exact finite convolution of the dilaton with the positive recursion. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset

def U (P : PsiTheory) (g p : ℕ) := normalized P g (List.replicate p 0) 0

def child (P : PsiTheory) (g p n : ℕ) :=
  normalizedChildren P g n ((List.replicate p 0).map Int.ofNat) 0

theorem hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩

theorem u_nonneg (P : PsiTheory) (g p : ℕ) (hp : 1 ≤ p) : 0 ≤ U P g p :=
  normalized_nonneg_nonempty P g _ (by simpa only [List.length_replicate] using hp) 0 hzero

theorem child_nonneg (P : PsiTheory) {g p : ℕ} (hs : Stable g p) (n : ℕ) :
    0 ≤ child P g p n := by
  refine normalizedChildren_nonneg_step P g n _ ?_ ?_ 0 hzero
  · simp only [List.length_map, List.length_replicate]
    unfold complexity
    unfold Stable at hs
    omega
  · intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact Int.natCast_nonneg i

theorem child_zero (P : PsiTheory) (g p : ℕ) : child P g p 0 = 0 := by
  simp [child, normalizedChildren]

theorem child_one (P : PsiTheory) (g p : ℕ) : child P g p 1 = p * U P g p := by
  rw [show (p:ℝ) * U P g p = ∑ _ ∈ range p, U P g p by
    rw [sum_const, card_range, nsmul_eq_mul]]
  simp only [child, normalizedChildren, List.map_replicate, List.length_replicate,
    Nat.sub_self, range_zero, sum_empty, mul_zero, ite_self, add_zero]
  apply sum_congr rfl
  intro i hi
  have hl := mem_range.mp hi
  have he : (0 : ℕ) :: List.replicate (p-1) 0 = List.replicate p 0 := by
    rw [← List.replicate_succ, Nat.sub_add_cancel (by omega)]
  simp [hl, List.eraseIdx_replicate, he, U]

private theorem regroup (m : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ range (m+1), insertKernel i * ∑ j ∈ range (m-i+1),
      realCoeff (barK 0) j * u (i+j)) =
    Real.pi ^ 2 * ∑ n ∈ range (m+1),
      if 1 ≤ n then dilatonCoeff 0 n * u n else 0 := by
  let f (i j : ℕ) := insertKernel i * realCoeff (barK 0) j * u (i+j)
  calc
    _ = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1-i), f i j := by
      apply sum_congr rfl
      intro i hi
      have hm := mem_range.mp hi
      simp only [show m-i+1 = m+1-i by omega, mul_sum, f, mul_assoc]
    _ = ∑ n ∈ range (m+1), ∑ i ∈ range (n+1), f i (n-i) :=
      (sum_range_diag_flip (m+1) f).symm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      have he (i : ℕ) (hi : i ∈ range (n+1)) : f i (n-i) =
          insertKernel i * realCoeff (barK 0) (n-i) * u n := by
        simp only [f, Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]
      rw [sum_congr rfl he, ← sum_mul, insert_convolution]
      split <;> simp [mul_assoc]

theorem insert_id (P : PsiTheory) {g p : ℕ} (hs : Stable g p) :
    Real.pi ^ 2 * (complexity g p * U P g p) =
      ∑ n ∈ range (dimension g (p+1)+1), insertKernel n * child P g p n := by
  have hh : 2 ≤ complexity g ((List.replicate p 0).length+1) := by
    simp only [List.length_replicate]
    unfold Stable at hs
    unfold complexity
    omega
  have h := regroup (dimension g (p+1)) (fun n => normalized P g (n :: List.replicate p 0) 0)
  rw [U, shifted_dilaton P g p hs 0 ⟨le_rfl, y₀_pos⟩, ← h]
  apply sum_congr rfl
  intro i hi
  congr 1
  have he := normalized_kernel_operator P g 0 (List.replicate p 0) 0 hh (by simp) hzero i
    (by simpa [deficit] using mem_range_succ_iff.mp hi)
  simpa [deficit, child] using he

theorem positive_id (P : PsiTheory) {g p : ℕ} (hs : Stable g p) :
    U P g (p+1) = ∑ n ∈ range (dimension g (p+1)+1), WP.theta 0 n * child P g p n := by
  have hh : 2 ≤ complexity g ((List.replicate p 0).length+1) := by
    simp only [List.length_replicate]
    unfold Stable at hs
    unfold complexity
    omega
  simpa [U, List.replicate_succ, deficit, child] using
    normalized_positive_convolution P g 0 (List.replicate p 0) 0 hh (by simp) hzero

end WP.Coefficients.MZ
