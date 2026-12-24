import Papers.WP.Proof.Weighted.V5Foundations.SeparatingEnvelope.ActualSeparatingEnvelopeTerms
/-! The complete printed H37 finite sum, with the actual valid-node supremum. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsSeparatingEnvelopeProof
open WP WP.V5.Task2.Foundations Set
open scoped BigOperators
theorem complete_separating_gamma_envelope_proved :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
      ∃ C : ℝ, 0 < C ∧ ∀ g pivot : ℕ, ∀ d : List ℕ, 2 ≤ g →
        (pivot::d).sum ≤ dimension g (d.length+1) →
        (∑ g₁ ∈ Finset.range (g+1), ∑ I ∈ (Finset.range d.length).powerset,
          let n₁ := I.card+1
          let n₂ := d.length-I.card+1
          let h₁ := complexity g₁ n₁
          let h₂ := complexity (g-g₁) n₂
          if Stable g₁ n₁ ∧ Stable (g-g₁) n₂ then
            Real.Gamma h₁*Real.Gamma h₂/Real.Gamma (complexity g (d.length+1)) *
              separatingNodeWeightSup c g pivot d g₁ I *
                Real.exp ((1/12:ℝ)*min h₁ h₂)
          else 0) ≤ C*(1+(inactive (pivot::d):ℝ)) /
            Real.rpow (complexity g (d.length+1)) (3/2:ℝ) := by
  classical
  refine ⟨1,by norm_num,?_⟩
  intro c hc
  obtain ⟨C,hC,hprofile⟩ := actual_node_sup_profile c hc.1
  obtain ⟨D,hD,htotal⟩ := actual_partitionGamma_total
  refine ⟨2*C*D,by positivity,?_⟩
  intro g pivot d hg hd
  let S := (Finset.range (g+1)) ×ˢ (Finset.range d.length).powerset
  have hnon (iI:ℕ×Finset ℕ) : 0 ≤ partitionGammaTerm (inactiveIndices d) g d.length iI.1 iI.2 :=
    partitionGammaTerm_nonneg_for_envelope _ _ _ _ _
  have hpoint (iI:ℕ×Finset ℕ) (hiI:iI∈S) :
      (if separatingOrientation g d.length iI then envelopeSplitTerm c g pivot d iI else 0) ≤
        C*partitionGammaTerm (inactiveIndices d) g d.length iI.1 iI.2 := by
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hiI).1
    have hI := Finset.mem_powerset.mp (Finset.mem_product.mp hiI).2
    split_ifs with hor
    · exact envelopeSplitTerm_profile c C hC.le hprofile g pivot d hg iI.1 (by omega) iI.2 hI hor
    · exact mul_nonneg hC.le (hnon iI)
  have horient : (∑ iI∈S,envelopeSplitTerm c g pivot d iI) ≤
      2*(∑ iI∈S,if separatingOrientation g d.length iI then envelopeSplitTerm c g pivot d iI else 0) := by
    apply sum_le_twice_oriented S (separatingLabelSwap g d.length)
      (envelopeSplitTerm c g pivot d) (separatingOrientation g d.length)
    · exact separatingLabelSwap_mem g d.length
    · exact separatingLabelSwap_involutive g d.length
    · intro iI hiI
      have hi := Finset.mem_range.mp (Finset.mem_product.mp hiI).1
      have hI := Finset.mem_powerset.mp (Finset.mem_product.mp hiI).2
      exact envelopeSplitTerm_swap c g pivot d iI.1 (by omega) iI.2 hI
    · intro iI _;exact envelopeSplitTerm_nonneg c g pivot d iI
    · exact separatingOrientation_cover g d.length
  have hsump : (∑ iI∈S,C*partitionGammaTerm (inactiveIndices d) g d.length iI.1 iI.2) =
      C*(∑ i∈Finset.range (g+1),∑ I∈(Finset.range d.length).powerset,partitionGammaTerm (inactiveIndices d) g d.length i I) := by
    rw [←Finset.mul_sum]
    dsimp [S]
    rw [Finset.sum_product]
  have hinactive : inactive d ≤ inactive (pivot::d) := by rw [inactive_cons_eq];split_ifs <;> omega
  have hp : 0 < Real.rpow (complexity g (d.length+1):ℝ) (3/2:ℝ) := Real.rpow_pos_of_pos (by
    exact_mod_cast (show 0 < complexity g (d.length+1) by unfold complexity;omega)) _
  change (∑ i∈Finset.range (g+1),∑ I∈(Finset.range d.length).powerset,envelopeSplitTerm c g pivot d (i,I)) ≤ _
  rw [←Finset.sum_product]
  change (∑ iI∈S,envelopeSplitTerm c g pivot d iI) ≤ _
  calc
    _ ≤ 2*(∑ iI∈S,C*partitionGammaTerm (inactiveIndices d) g d.length iI.1 iI.2) :=
      horient.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) (by norm_num))
    _ = 2*C*(∑ i∈Finset.range (g+1),∑ I∈(Finset.range d.length).powerset,partitionGammaTerm (inactiveIndices d) g d.length i I) := by rw [hsump];ring
    _ ≤ 2*C*(D*(1+(inactive d:ℝ))/Real.rpow (complexity g (d.length+1)) (3/2:ℝ)) :=
      mul_le_mul_of_nonneg_left (htotal g pivot d hg hd) (by positivity)
    _ ≤ _ := by
      have hi : (inactive d:ℝ) ≤ inactive (pivot::d) := by exact_mod_cast hinactive
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp.le
      have hh := mul_le_mul_of_nonneg_left (add_le_add_left hi 1) (show 0 ≤ 2*C*D by positivity)
      nlinarith [hh]

end WP.V5.FoundationsSeparatingEnvelopeProof
