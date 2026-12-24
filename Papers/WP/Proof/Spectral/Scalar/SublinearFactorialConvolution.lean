import Papers.WP.Proof.Spectral.V5NumericalDefinitions
import Papers.WP.Proof.Critical.CutGammaConvolution

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open Finset WP.V5.Task2.CriticalMoving

/-- A finite box with an independent total degree; enlarging the box only
adds nonnegative summands. No asymptotic or tail estimate is stored here. -/
def factorialBox (w B K : ℕ) : ℝ :=
  ∑ z : Fin w → Fin (B+1),
    if (∑ i : Fin w, (z i).val) = K then
      ∏ i : Fin w, ((z i).val.factorial : ℝ) else 0

theorem factorialBox_nonneg (w B K : ℕ) : 0 ≤ factorialBox w B K := by
  unfold factorialBox
  exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Delete one literal coordinate, retaining its exact factorial and total. -/
theorem factorialBox_coordinate (w B K : ℕ) (j : Fin (w+1)) (p : ℕ → Prop)
    [DecidablePred p] :
    (∑ z : Fin (w+1) → Fin (B+1),
      if (∑ i, (z i).val) = K ∧ p (z j).val then
        ∏ i, ((z i).val.factorial : ℝ) else 0) =
    ∑ a : Fin (B+1), if p a.val ∧ a.val ≤ K then
      (a.val.factorial : ℝ)*factorialBox w B (K-a.val) else 0 := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (w+1) => Fin (B+1)) j).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  change (∑ z : Fin w → Fin (B+1),
    if (∑ i, (j.insertNth (α := fun _ : Fin (w+1) => Fin (B+1)) a z i).val) = K ∧ p (j.insertNth (α := fun _ : Fin (w+1) => Fin (B+1)) a z j).val then
      ∏ i, ((j.insertNth (α := fun _ : Fin (w+1) => Fin (B+1)) a z i).val.factorial : ℝ) else 0) = _
  simp_rw [Fin.sum_univ_succAbove _ j, Fin.prod_univ_succAbove _ j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases hp : p a.val
  · by_cases ha : a.val ≤ K
    · rw [ite_eq_left ⟨hp,ha⟩,factorialBox,mul_sum]
      apply sum_congr rfl
      intro z _
      have he : a.val + ∑ i, (z i).val = K ↔ (∑ i, (z i).val) = K-a.val := by omega
      simp only [hp,and_true,he,mul_ite,mul_zero]
    · rw [ite_eq_right (by simp [ha])]
      apply sum_eq_zero
      intro z _
      have he : ¬a.val + ∑ i, (z i).val = K := by omega
      simp only [he,false_and,ite_false]
  · simp only [hp,and_false,false_and,ite_false,sum_const_zero]

theorem factorialBox_one_le (B K : ℕ) : factorialBox 1 B K ≤ (K.factorial : ℝ) := by
  classical
  by_cases hk : K ≤ B
  · let z₀ : Fin 1 → Fin (B+1) := fun _ => ⟨K,by omega⟩
    have he : factorialBox 1 B K = (K.factorial : ℝ) := by
      unfold factorialBox
      rw [sum_eq_single z₀]
      · simp [z₀]
      · intro z _ hne
        have hn : (∑ i : Fin 1, (z i).val) ≠ K := by
          intro h
          apply hne
          ext i
          have hi : i=0 := Subsingleton.elim _ _
          subst i
          simpa [z₀] using h
        simp only [ite_eq_right hn]
      · simp
    exact he.le
  · have he : factorialBox 1 B K = 0 := by
      unfold factorialBox
      apply sum_eq_zero
      intro z _
      have hn : (∑ i : Fin 1, (z i).val) ≠ K := by
        simp only [Fin.sum_univ_one]
        have := (z 0).isLt
        omega
      simp only [ite_eq_right hn]
    rw [he]
    positivity

/-- The exact 3^(w-1) constant, uniformly for every box and total. -/
theorem factorialBox_bound (w B K : ℕ) (hw : 1 ≤ w) :
    factorialBox w B K ≤ (3 : ℝ)^(w-1)*(K.factorial : ℝ) := by
  classical
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  induction w generalizing K with
  | zero => simpa using factorialBox_one_le B K
  | succ w ih =>
    have he : factorialBox (w+2) B K =
        ∑ a : Fin (B+1), if a.val ≤ K then
          (a.val.factorial : ℝ)*factorialBox (w+1) B (K-a.val) else 0 := by
      simpa only [factorialBox,and_true,true_and,ite_true] using
        factorialBox_coordinate (w+1) B K 0 (fun _ => True)
    rw [he]
    calc
      _ ≤ ∑ a : Fin (B+1), if a.val ≤ K then
          (a.val.factorial : ℝ)*((3 : ℝ)^w*((K-a.val).factorial : ℝ)) else 0 := by
        apply sum_le_sum
        intro a _
        split_ifs with ha
        · exact mul_le_mul_of_nonneg_left (by simpa using ih (K-a.val) (by omega)) (by positivity)
        · rfl
      _ = (3 : ℝ)^w*∑ a : Fin (B+1), if a.val ≤ K then
          (a.val.factorial : ℝ)*((K-a.val).factorial : ℝ) else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        split_ifs <;> ring
      _ ≤ (3 : ℝ)^w*(∑ a ∈ range (K+1), (a.factorial : ℝ)*((K-a).factorial : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Fin.sum_univ_eq_sum_range (fun a : ℕ =>
          if a ≤ K then (a.factorial : ℝ)*((K-a).factorial : ℝ) else 0) (B+1)]
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro a ha
          exact mem_range.mpr (by have := (mem_filter.mp ha).2; omega)
        · intro a _ _; positivity
      _ ≤ (3 : ℝ)^w*(3*(K.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (WP.Critical.cut_factorial_convolution_bound K) (by positivity)
      _ = _ := by change (3 : ℝ)^w*(3*(K.factorial : ℝ)) = 3^(w+1)*(K.factorial : ℝ); rw [pow_succ]; ring

/-- The complete first conjunct of the old Appendix S numerical head. -/
theorem sublinear_factorial_convolution_proved (w K : ℕ) (hw : 1 ≤ w) :
    factorialConvolution w K ≤ 3^(w-1)*(K.factorial : ℝ) :=
  factorialBox_bound w K K hw

end WP.V5.Stage1.CriticalMovingNumerics
