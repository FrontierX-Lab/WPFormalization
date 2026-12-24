import Papers.WP.Proof.Spectral.Huang.Records.RetainedRecords

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

lemma record_shift_add {k : ℕ} {p : CarrierPattern k} {R : ℕ}
    (c : RetainedCode p R) (h : ℕ) :
    c.shift h+p.pairs.card+p.blocks.card=h+k+∑B:p.Block,c.genus B := by
  have hp := pattern_components_le_slots p
  unfold RetainedCode.shift
  omega

lemma record_deficit_add {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) :
    c.val.deficit h a+1=carrierComplexity h a k+p.blocks.card+
      ∑B∈univ.erase c.val.star,(2*c.val.genus B+c.val.cusps B+B.val.card-3) := by
  have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity;omega
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  unfold RetainedCode.deficit
  omega

/-- The finite record itself enforces the exact marked-count relation. This
identity is derived from slot Euler and small stability, never stored as a field. -/
theorem record_shift_outside_identity {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) :
    2*c.val.shift h+c.val.outside a=c.val.deficit h a+c.val.star.val.card := by
  classical
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hs := slot_budget p
  have hse := sum_erase_add univ (fun B:p.Block => B.val.card) (mem_univ c.val.star)
  have hge := sum_erase_add univ c.val.genus (mem_univ c.val.star)
  have hce := sum_erase_add univ c.val.cusps (mem_univ c.val.star)
  rw [c.property.1,add_zero] at hge
  rw [c.property.2.1,add_zero] at hce
  have hloc : (∑B∈univ.erase c.val.star,((2*c.val.genus B+c.val.cusps B+B.val.card-3)+3)) =
      ∑B∈univ.erase c.val.star,(2*c.val.genus B+c.val.cusps B+B.val.card) := by
    apply sum_congr rfl
    intro B hB
    have hstB := c.property.2.2.1 B (mem_erase.mp hB).1
    omega
  simp only [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ c.val.star),
    card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id,←mul_sum] at hloc
  have hdef := record_deficit_add c hst
  have hshift := record_shift_add c.val h
  have hm : carrierComplexity h a k+2=2*h+a+k := by unfold carrierComplexity;omega
  unfold RetainedCode.outside
  omega

lemma record_star_slots_le_shift {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) : c.val.star.val.card ≤ c.val.shift h+1 := by
  classical
  have hs := slot_budget p
  have hse := sum_erase_add univ (fun B:p.Block => B.val.card) (mem_univ c.val.star)
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hsum : p.blocks.card-1 ≤ ∑B∈univ.erase c.val.star,B.val.card := by
    calc
      _ = ∑_B∈univ.erase c.val.star,1 := by simp
      _ ≤ _ := sum_le_sum (fun B _ => (p.block_nonempty B).card_pos)
  have hshift := record_shift_add c.val h
  omega

/-- Both the genus shift and the single outside-cusp budget are at most delta+1. -/
lemma record_shift_outside_budget {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) :
    c.val.shift h+c.val.outside a ≤ c.val.deficit h a+1 := by
  have hi := record_shift_outside_identity c hst
  have hk := record_star_slots_le_shift c
  omega

lemma record_outside_le_order {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) : c.val.outside a ≤ R+1 := by
  have hb := record_shift_outside_budget c hst
  have hr := c.property.2.2.2
  omega

lemma record_shift_le_order {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) : c.val.shift h ≤ R+1 := by
  have hb := record_shift_outside_budget c hst
  have hr := c.property.2.2.2
  omega

/-- Exact argument p of the independent shifted-volume lemma, on available
cusp allocations. It is positive because the actual giant block is nonempty. -/
lemma record_marked_count {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (n : ℕ)
    (hn : c.val.outside a ≤ n) :
    n+2*c.val.shift h-c.val.deficit h a=n-c.val.outside a+c.val.star.val.card ∧
      1 ≤ n-c.val.outside a+c.val.star.val.card := by
  have hi := record_shift_outside_identity c hst
  have hk : 1 ≤ c.val.star.val.card := (p.block_nonempty c.val.star).card_pos
  omega

end WP.V5.Spectral.RetainedProof
