import Papers.WP.Proof.Comparison.ZeroPotential
/-! Literal finite birth/death counts in a single actual recursion layer.
No probability estimate is a structure field or a new assumption. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBirthDeathProof
open Set

def eventLayer (pivot : ℕ) (d : List ℕ) (l : ℕ) (f : List ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range d.length, (2*(d[j]!:ℝ)+1)*
    (if 1 ≤ pivot+d[j]!+l then f (mergerProfile pivot d l j) else 0))+
      2*∑ u ∈ Finset.range (pivot+l-1), f (contractionProfile pivot d l u)
def birthLayer (pivot : ℕ) (d : List ℕ) (l : ℕ) : ℝ :=
  eventLayer pivot d l (fun ds => if zeros (pivot::d) < zeros ds then 1 else 0)
def deathLayer (pivot : ℕ) (d : List ℕ) (l : ℕ) : ℝ :=
  eventLayer pivot d l (fun ds => if zeros ds < zeros (pivot::d) then 1 else 0)

lemma eventLayer_nonneg (pivot : ℕ) (d : List ℕ) (l : ℕ) (f : List ℕ → ℝ)
    (hf : ∀ ds, 0 ≤ f ds) : 0 ≤ eventLayer pivot d l f := by
  unfold eventLayer
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (by positivity)
    split_ifs
    · exact hf _
    · rfl
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun u _ => hf _))
lemma deathLayer_nonneg (pivot : ℕ) (d : List ℕ) (l : ℕ) :
    0 ≤ deathLayer pivot d l :=
  eventLayer_nonneg pivot d l _ (fun ds => by split_ifs <;> norm_num)

lemma positive_merger_zero_count_le (pivot : ℕ) (d : List ℕ) (l j : ℕ)
    (hp : 1 ≤ pivot) (hj : j < d.length) :
    zeros (mergerProfile pivot d l j) ≤ zeros (pivot::d) := by
  have hperm : (d[j]!::d.eraseIdx j).Perm d := by simpa [hj] using List.getElem_cons_eraseIdx_perm hj
  have he := (counts_antitone_head d[j]! (pivot+d[j]!+l-1) (d.eraseIdx j) (by omega)).1
  have hp0 : pivot ≠ 0 := by omega
  simpa only [mergerProfile,zeros_perm hperm,zeros_cons_eq,hp0,ite_false,add_zero] using he

lemma positive_zero_merger_dies (pivot : ℕ) (d : List ℕ) (l j : ℕ)
    (hp : 1 ≤ pivot) (hj : j < d.length) (hz : d[j]! = 0) (hex : pivot+l ≠ 1) :
    zeros (mergerProfile pivot d l j) < zeros (pivot::d) := by
  have hperm : (0::d.eraseIdx j).Perm d := by
    have h : (d[j]!::d.eraseIdx j).Perm d := by simpa [hj] using List.getElem_cons_eraseIdx_perm hj
    simpa only [hz] using h
  have hcount : zeros d = zeros (d.eraseIdx j)+1 := by
    rw [←zeros_perm hperm]
    simp [zeros_cons_eq]
  have hp0 : pivot ≠ 0 := by omega
  have hk : pivot+l-1 ≠ 0 := by omega
  simp only [mergerProfile,hz,add_zero,zeros_cons_eq,hp0,hk,ite_false,add_zero,hcount]
  omega

lemma positive_birth_layer_le_four (pivot : ℕ) (d : List ℕ) (l : ℕ) (hp : 1 ≤ pivot) :
    birthLayer pivot d l ≤ 4 := by
  have hm : (∑ j ∈ Finset.range d.length, (2*(d[j]!:ℝ)+1)*
      (if 1 ≤ pivot+d[j]!+l then
        (if zeros (pivot::d) < zeros (mergerProfile pivot d l j) then (1:ℝ) else 0) else 0))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hzero := positive_merger_zero_count_le pivot d l j hp (Finset.mem_range.mp hj)
    simp only [ite_eq_right (not_lt_of_ge hzero),ite_self,mul_zero]
  have hc : (∑ u ∈ Finset.range (pivot+l-1),
      if zeros (pivot::d) < zeros (contractionProfile pivot d l u) then (1:ℝ) else 0) ≤ 2 := by
    have hterm : ∀ u ∈ Finset.range (pivot+l-1),
        (if zeros (pivot::d) < zeros (contractionProfile pivot d l u) then (1:ℝ) else 0) ≤
          (if u=0 ∨ (pivot+l-1)-1-u=0 then 1 else 0) := by
      intro u hu
      have hp0 : pivot ≠ 0 := by omega
      split_ifs with hb hz
      · rfl
      · have hu0 : u ≠ 0 := by omega
        have hv0 : pivot+l-2-u ≠ 0 := by omega
        simp only [contractionProfile,zeros_cons_eq,hp0,hu0,hv0,ite_false,add_zero] at hb
        omega
      · norm_num
      · rfl
    have hh := Finset.sum_le_sum hterm
    have hcard : (∑ u ∈ Finset.range (pivot+l-1),
        if u=0 ∨ (pivot+l-1)-1-u=0 then (1:ℝ) else 0) ≤ 2 := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast zeroPairIndices_card (pivot+l-1)
    exact hh.trans hcard
  unfold birthLayer eventLayer
  rw [hm]
  linarith

end WP.V5.FoundationsBirthDeathProof
