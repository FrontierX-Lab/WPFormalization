import Papers.WP.Proof.Comparison.V5Foundations.ActualBirthDeathLayers
/-! Exact printed positive-pivot birth/death layer comparison. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBirthDeathProof

lemma positive_death_layer_lower (pivot : ℕ) (d : List ℕ) (l : ℕ)
    (hp : 1 ≤ pivot) (hex : pivot+l ≠ 1) :
    (zeros (pivot::d):ℝ) ≤ deathLayer pivot d l := by
  have ht : ∀ j ∈ Finset.range d.length,
      (if d[j]! = 0 then (1:ℝ) else 0) ≤ (2*(d[j]!:ℝ)+1)*
        (if 1 ≤ pivot+d[j]!+l then
          (if zeros (mergerProfile pivot d l j) < zeros (pivot::d) then 1 else 0) else 0) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hv : 1 ≤ pivot+d[j]!+l := by omega
    rw [ite_eq_left hv]
    by_cases hz : d[j]! = 0
    · rw [ite_eq_left hz,ite_eq_left (positive_zero_merger_dies pivot d l j hp hj' hz hex),hz]
      norm_num
    · rw [ite_eq_right hz]
      split_ifs <;> positivity
  have hs := Finset.sum_le_sum ht
  have hc : (∑ j ∈ Finset.range d.length, if d[j]! = 0 then (1:ℝ) else 0) = (zeros d:ℝ) := by
    exact_mod_cast zero_index_sum d
  rw [hc] at hs
  have hp0 : pivot ≠ 0 := by omega
  have hparent : zeros (pivot::d)=zeros d := by simp [zeros_cons_eq,hp0]
  rw [hparent]
  unfold deathLayer eventLayer
  have hn : 0 ≤ ∑ u ∈ Finset.range (pivot+l-1),
      (if zeros (contractionProfile pivot d l u) < zeros (pivot::d) then (1:ℝ) else 0) :=
    Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  linarith

lemma positive_exception_birth_zero (pivot : ℕ) (d : List ℕ) (l : ℕ)
    (hp : 1 ≤ pivot) (hex : pivot+l=1) : birthLayer pivot d l=0 := by
  unfold birthLayer eventLayer
  have hk : pivot+l-1=0 := by omega
  rw [hk]
  simp only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have he := positive_merger_zero_count_le pivot d l j hp (Finset.mem_range.mp hj)
  simp only [ite_eq_right (not_lt_of_ge he),ite_self,mul_zero]

theorem positive_birth_death_layer (pivot : ℕ) (d : List ℕ) (l : ℕ) (hp : 1 ≤ pivot) :
    (zeros (pivot::d):ℝ)*birthLayer pivot d l ≤ 4*deathLayer pivot d l := by
  by_cases hex : pivot+l=1
  · rw [positive_exception_birth_zero pivot d l hp hex,mul_zero]
    exact mul_nonneg (by norm_num) (deathLayer_nonneg pivot d l)
  · have hB := positive_birth_layer_le_four pivot d l hp
    have hD := positive_death_layer_lower pivot d l hp hex
    have hm := mul_le_mul_of_nonneg_left hB (show 0 ≤ (zeros (pivot::d):ℝ) by positivity)
    nlinarith

end WP.V5.FoundationsBirthDeathProof
