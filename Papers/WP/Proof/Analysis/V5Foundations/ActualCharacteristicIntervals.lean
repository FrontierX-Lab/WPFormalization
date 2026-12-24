import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicCatalog
/-! The actual IVT witnesses refine the same exhaustive catalog to the
literal two half intervals in each positive sine interval. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicZerosProof
open Set WP.Analysis

lemma root_equal_catalog_slot (Y : ℝ) (u : ℕ → ℝ)
    (hu : ∀ j : ℕ,u j<((j:ℝ)+3/2)*Real.pi)
    (hl : ∀ j : ℕ,j≠0 → ((j:ℝ)+1/2)*Real.pi<u j)
    (hall : ∀ t : ℝ,0<t → K Y (((t^2-4*Y)/2:ℝ):ℂ)=0 → ∃ j,t=u j)
    (t : ℝ) (m : ℕ) (ht : 0<t) (hz : K Y (((t^2-4*Y)/2:ℝ):ℂ)=0)
    (hupper : t<((m:ℝ)+3/2)*Real.pi)
    (hlower : m=0 ∨ ((m:ℝ)+1/2)*Real.pi<t) : t=u m := by
  obtain ⟨k,hk⟩ := hall t ht hz
  subst t
  have he := slot_index_unique u hu hl k m hupper hlower
  rw [he]

lemma actual_catalog_refinement (Y : ℝ) (hY : Y ∈ Ioo 0 y₀) (u : ℕ → ℝ)
    (hu : ∀ j : ℕ,u j<((j:ℝ)+3/2)*Real.pi)
    (hl : ∀ j : ℕ,j≠0 → ((j:ℝ)+1/2)*Real.pi<u j)
    (hall : ∀ t : ℝ,0<t → K Y (((t^2-4*Y)/2:ℝ):ℂ)=0 → ∃ j,t=u j) :
    u 0 ∈ Ioo (2*Real.sqrt Y) Real.pi ∧
      ∀ j : ℕ,1 ≤ j →
        u (2*j-1) ∈ Ioo (2*(j:ℝ)*Real.pi) ((2*(j:ℝ)+1/2)*Real.pi) ∧
        u (2*j) ∈ Ioo ((2*(j:ℝ)+1/2)*Real.pi) ((2*(j:ℝ)+1)*Real.pi) := by
  constructor
  · obtain ⟨t,ht,htr⟩ := deformedSineReal_first_zero Y hY
    have hz := deformedSineReal_zero_complex Y t htr
    have he := root_equal_catalog_slot Y u hu hl hall t 0 ht.1 hz (by
      norm_num only [Nat.cast_zero,zero_add]
      nlinarith [ht.2,Real.pi_pos]) (Or.inl rfl)
    rw [←he]
    exact ⟨root_above_branch Y hY t ht.1 hz,ht.2⟩
  · intro j hj
    obtain ⟨⟨a,ha,har⟩,⟨b,hb,hbr⟩⟩ := deformedSineReal_two_zeros Y hY j hj
    have haz := deformedSineReal_zero_complex Y a har
    have hbz := deformedSineReal_zero_complex Y b hbr
    have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj
    have ha0 : 0<a := by nlinarith [ha.1,Real.pi_pos]
    have hb0 : 0<b := by nlinarith [hb.1,Real.pi_pos]
    have hmc : ((2*j-1:ℕ):ℝ)=2*(j:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*j)]
      push_cast
      ring
    have hea := root_equal_catalog_slot Y u hu hl hall a (2*j-1) ha0 haz (by
      rw [hmc]
      linarith [ha.2]) (Or.inr (by rw [hmc];nlinarith [ha.1,Real.pi_pos]))
    have heb := root_equal_catalog_slot Y u hu hl hall b (2*j) hb0 hbz (by
      push_cast
      nlinarith [hb.2,Real.pi_pos]) (Or.inr (by push_cast;exact hb.1))
    rw [←hea,←heb]
    exact ⟨ha,hb⟩

end WP.V5.FoundationsCharacteristicZerosProof
