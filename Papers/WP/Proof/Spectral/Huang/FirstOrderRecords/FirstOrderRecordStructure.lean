import Papers.WP.Proof.Spectral.Huang.FirstOrderRecords.FirstOrderTypes
import Papers.WP.Proof.Spectral.Huang.RecordCounting.RecordCoordinateBounds

noncomputable section
namespace WP.V5.Spectral.FirstOrderRecordsProof
open WP WP.V5.Spectral WP.V5.Spectral.RetainedProof WP.V5.Spectral.RawFollowup Finset

/-- The actual record Euler identity, not a kernel estimate, forces precisely
one giant complementary component at first order. -/
theorem first_order_record_euler {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    carrierComplexity h a k=1 ∧ r.val.deficit h a=1 ∧ p.blocks.card=1 := by
  have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity;omega
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have he := record_deficit_add r hst
  omega

lemma first_order_block_eq_star {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1)
    (B:p.Block) : B=r.val.star := by
  have hb := (first_order_record_euler r hst hd).2.2
  apply Subtype.ext
  exact (Finset.card_le_one.mp hb.le) B.val B.property r.val.star.val r.val.star.property

lemma first_order_record_coordinates {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    (∀B:p.Block,r.val.genus B=0) ∧ (∀B:p.Block,r.val.cusps B=0) := by
  constructor
  · intro B;rw [first_order_block_eq_star r hst hd B];exact r.property.1
  · intro B;rw [first_order_block_eq_star r hst hd B];exact r.property.2.1

lemma first_order_outside {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    r.val.outside a=a := by
  have hz := (first_order_record_coordinates r hst hd).2
  change a+(∑B:p.Block,r.val.cusps B)=a
  simp only [hz,sum_const_zero,add_zero]

lemma first_order_shift {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    r.val.shift h=h+k-(p.pairs.card+1) := by
  have hz := (first_order_record_coordinates r hst hd).1
  have hb := (first_order_record_euler r hst hd).2.2
  change h+k+(∑B:p.Block,r.val.genus B)-(p.pairs.card+p.blocks.card)=_
  simp only [hz,sum_const_zero,add_zero,hb]

/-- The full physical slot budget still counts each self-pair twice. -/
lemma first_order_slot_budget {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    2*p.pairs.card+r.val.star.val.card=k := by
  classical
  have hs : (∑B:p.Block,B.val.card)=r.val.star.val.card := by
    apply sum_eq_single r.val.star
    · intro B _hB hne
      exact False.elim (hne (first_order_block_eq_star r hst hd B))
    · intro hnot
      exact False.elim (hnot (mem_univ _))
  simpa only [hs] using slot_budget p

lemma first_order_no_small_blocks {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)(hd:r.val.deficit h a ≤ 1) :
    (univ:Finset p.Block).erase r.val.star=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  exact (mem_erase.mp hB).1 (first_order_block_eq_star r hst hd B)

/-- There is at most one first-order code on a fixed ACTUAL pattern, because
all stored giant coordinates are zero and the giant block is forced. -/
theorem first_order_record_unique {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r s:RetainedRecord p h a R)(hst:3 ≤ 2*h+a+k)
    (hr:r.val.deficit h a ≤ 1)(hs:s.val.deficit h a ≤ 1) : r=s := by
  apply retained_record_ext r s
  · exact (first_order_block_eq_star r hst hr s.val.star).symm
  · intro B
    rw [(first_order_record_coordinates r hst hr).1 B,(first_order_record_coordinates s hst hs).1 B]
  · intro B
    rw [(first_order_record_coordinates r hst hr).2 B,(first_order_record_coordinates s hst hs).2 B]

/-- Exactly the five reduced configurations after retaining physical self-
pairs. In particular the pants self-pair is NOT silently discarded. This is
classification; it does not yet count the three labelled self-pair choices. -/
theorem first_order_five_configurations {k:ℕ}{p:CarrierPattern k}{h a R:ℕ}
    (r:RetainedRecord p h a R)(hk:1 ≤ k)(hst:3 ≤ 2*h+a+k)
    (hd:r.val.deficit h a ≤ 1) :
    (h=0 ∧ a=0 ∧ k=3 ∧ p.pairs.card=0 ∧ r.val.star.val.card=3) ∨
    (h=0 ∧ a=0 ∧ k=3 ∧ p.pairs.card=1 ∧ r.val.star.val.card=1) ∨
    (h=0 ∧ a=1 ∧ k=2 ∧ p.pairs.card=0 ∧ r.val.star.val.card=2) ∨
    (h=0 ∧ a=2 ∧ k=1 ∧ p.pairs.card=0 ∧ r.val.star.val.card=1) ∨
    (h=1 ∧ a=0 ∧ k=1 ∧ p.pairs.card=0 ∧ r.val.star.val.card=1) := by
  have ht := (complexity_one_types h a k hk hst).mp (first_order_record_euler r hst hd).1
  have hslot := first_order_slot_budget r hst hd
  have hstar : 1 ≤ r.val.star.val.card := (p.block_nonempty r.val.star).card_pos
  rcases ht with h0|h1|h2|h3
  · have hpair : p.pairs.card=0 ∨ p.pairs.card=1 := by omega
    rcases hpair with hp|hp
    · left;exact ⟨h0.1,h0.2.1,h0.2.2,hp,by omega⟩
    · right;left;exact ⟨h0.1,h0.2.1,h0.2.2,hp,by omega⟩
  · right;right;left
    exact ⟨h1.1,h1.2.1,h1.2.2,by omega,by omega⟩
  · right;right;right;left
    exact ⟨h2.1,h2.2.1,h2.2.2,by omega,by omega⟩
  · right;right;right;right
    exact ⟨h3.1,h3.2.1,h3.2.2,by omega,by omega⟩

end WP.V5.Spectral.FirstOrderRecordsProof
