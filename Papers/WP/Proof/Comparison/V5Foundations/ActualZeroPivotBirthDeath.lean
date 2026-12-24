import Papers.WP.Proof.Comparison.V5Foundations.ActualPositivePivotBirthDeath
/-! The printed all-zero case: births occur only at layer2 and the
comparison is asserted only for at least two zero labels. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBirthDeathProof

lemma zero_pivot_merger_dies (d : List ℕ) (hd : ∀ k ∈ d,k=0) (l j : ℕ)
    (hj : j < d.length) : zeros (mergerProfile 0 d l j) < zeros (0::d) := by
  have hz : d[j]! = 0 := hd _ (by simp [hj])
  have hperm : (0::d.eraseIdx j).Perm d := by
    have h : (d[j]!::d.eraseIdx j).Perm d := by simpa [hj] using List.getElem_cons_eraseIdx_perm hj
    simpa only [hz] using h
  have hc : zeros d=zeros (d.eraseIdx j)+1 := by rw [←zeros_perm hperm];simp [zeros_cons_eq]
  have he := (zeros_cons_bounds (0+d[j]!+l-1) (d.eraseIdx j)).2
  simp only [mergerProfile,zeros_cons_eq,ite_true] at *
  omega

lemma zero_pivot_birth_layer (d : List ℕ) (hd : ∀ k ∈ d,k=0) (l : ℕ) :
    birthLayer 0 d l = if l=2 then 2 else 0 := by
  have hm : (∑ j ∈ Finset.range d.length, (2*(d[j]!:ℝ)+1)*
      (if 1 ≤ 0+d[j]!+l then
        (if zeros (0::d) < zeros (mergerProfile 0 d l j) then (1:ℝ) else 0) else 0))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he := zero_pivot_merger_dies d hd l j (Finset.mem_range.mp hj)
    simp only [ite_eq_right (not_lt_of_ge he.le),ite_self,mul_zero]
  unfold birthLayer eventLayer
  rw [hm,zero_add]
  by_cases hl : l=2
  · subst l
    have he : zeros (0::d) < zeros (contractionProfile 0 d 2 0) := by
      simp only [contractionProfile,Nat.zero_add,Nat.reduceSub,zeros_cons_eq,ite_true]
      omega
    simp only [Nat.reduceSub,Finset.sum_range_succ,Finset.range_zero,
      Finset.sum_empty,ite_eq_left he,zero_add,ite_true]
    norm_num
  · have hsum : (∑ u ∈ Finset.range (0+l-1),
        if zeros (0::d) < zeros (contractionProfile 0 d l u) then (1:ℝ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hu' := Finset.mem_range.mp hu
      have he : ¬zeros (0::d) < zeros (contractionProfile 0 d l u) := by
        simp only [contractionProfile,Nat.zero_add,zeros_cons_eq,ite_true]
        split_ifs <;> omega
      exact ite_eq_right he
    rw [hsum,ite_eq_right hl,mul_zero]

lemma zero_pivot_death_layer_lower (d : List ℕ) (hd : ∀ k ∈ d,k=0) (l : ℕ) (hl : 1 ≤ l) :
    (d.length:ℝ) ≤ deathLayer 0 d l := by
  have hm : (∑ j ∈ Finset.range d.length, (2*(d[j]!:ℝ)+1)*
      (if 1 ≤ 0+d[j]!+l then
        (if zeros (mergerProfile 0 d l j) < zeros (0::d) then (1:ℝ) else 0) else 0))=(d.length:ℝ) := by
    calc _ = ∑ j ∈ Finset.range d.length,(1:ℝ) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hj' := Finset.mem_range.mp hj
              have hz : d[j]! = 0 := hd _ (by simp [hj'])
              rw [ite_eq_left (zero_pivot_merger_dies d hd l j hj'),hz]
              norm_num only [Nat.zero_add,Nat.cast_zero,mul_zero,zero_add,mul_one,ite_eq_left hl]
         _ = _ := by simp
  unfold deathLayer eventLayer
  rw [hm]
  have hn : 0 ≤ ∑ u ∈ Finset.range (0+l-1),
      if zeros (contractionProfile 0 d l u) < zeros (0::d) then (1:ℝ) else 0 :=
    Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  linarith

theorem zero_birth_death_layer (d : List ℕ) (hd : ∀ k ∈ d,k=0) (l : ℕ)
    (hZ : 2 ≤ zeros (0::d)) :
    (zeros (0::d):ℝ)*birthLayer 0 d l ≤ 4*deathLayer 0 d l := by
  by_cases hl : l=2
  · subst l
    rw [zero_pivot_birth_layer d hd 2,ite_eq_left rfl]
    have hD := zero_pivot_death_layer_lower d hd 2 (by omega)
    have hr : d=List.replicate d.length 0 := List.eq_replicate_iff.mpr ⟨rfl,hd⟩
    have hc : zeros (0::d)=d.length+1 := by rw [hr];simp [zeros]
    have hzR : (2:ℝ) ≤ zeros (0::d) := by exact_mod_cast hZ
    rw [hc] at *
    push_cast at *
    nlinarith
  · rw [zero_pivot_birth_layer d hd l,ite_eq_right hl,mul_zero]
    exact mul_nonneg (by norm_num) (deathLayer_nonneg 0 d l)

end WP.V5.FoundationsBirthDeathProof
