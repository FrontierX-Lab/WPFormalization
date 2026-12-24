import Papers.WP.Proof.Local.FullTwoCarrierMatching.FullPatterns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.V5.SourceUnbox
variable {k:ℕ}(p:FullSlotPattern k)

abbrev EmptyPair:Type:={s//s∈p.pairs}

def emptyPairLab (s:EmptyPair p):Fin 2≃{i:Fin k//i∈s.val}:=
  (Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_coe] using p.pair_card s.val s.property)).symm

theorem empty_pairs_common (s t:EmptyPair p){i:Fin k}(hi:i∈s.val)(hj:i∈t.val):s=t := by
  apply Subtype.ext
  by_contra h
  exact Finset.disjoint_left.mp (p.pairs_disjoint s.property t.property h) hi hj

def emptySideSlot (q:EmptyPair p×Fin 2):Fin k:=(emptyPairLab p q.1 q.2).val

theorem emptySideSlot_injective:Function.Injective (emptySideSlot p) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ h
  change (emptyPairLab p s b).val=(emptyPairLab p t c).val at h
  have hst:s=t:=empty_pairs_common p s t (emptyPairLab p s b).property
    (h.symm ▸ (emptyPairLab p t c).property)
  subst t
  have hbc:b=c:=(emptyPairLab p s).injective (Subtype.ext h)
  subst c
  rfl

include p in
theorem emptySideSlot_surjective (hEmpty:p.blocks=∅):Function.Surjective (emptySideSlot p) := by
  intro i
  have hi:i∈p.pairs.biUnion id:=by
    have h:i∈p.pairs.biUnion id∪p.blocks.biUnion id:=by rw [p.covers];exact Finset.mem_univ _
    simpa only [hEmpty,Finset.biUnion_empty,Finset.union_empty] using h
  obtain ⟨s,hs,his⟩:=Finset.mem_biUnion.mp hi
  obtain ⟨b,hb⟩:=(emptyPairLab p ⟨s,hs⟩).surjective ⟨i,his⟩
  exact ⟨(⟨s,hs⟩,b),congrArg Subtype.val hb⟩

/-- Every original slot is the unique germ of its original pair. Empty
exterior contributes physical edges, not a fabricated zero placeholder. -/
def emptySlotEquiv (hEmpty:p.blocks=∅):(EmptyPair p×Fin 2)≃Fin k:=
  Equiv.ofBijective (emptySideSlot p) ⟨emptySideSlot_injective p,emptySideSlot_surjective p hEmpty⟩

theorem empty_slot_count (hEmpty:p.blocks=∅):k=2*p.pairs.card := by
  have h:=Fintype.card_congr (emptySlotEquiv p hEmpty)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,EmptyPair,Nat.mul_comm] using h.symm

end WP.V5.Stage1.FullJointMatching
