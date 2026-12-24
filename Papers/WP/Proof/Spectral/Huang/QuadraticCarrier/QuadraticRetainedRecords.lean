import Papers.WP.Proof.Spectral.Huang.QuadraticCarrier.SingletonCarrierPattern

noncomputable section
namespace WP.V5.Spectral.QuadraticCarrierProof
open WP WP.V5.Spectral WP.V5.Spectral.RetainedProof WP.V5.Spectral.FirstOrderRecordsProof Finset

/-- Every actual valid record of the one-slot two-cusp carrier has deficit1,
regardless of the record cutoff. There are no non-giant block coordinates. -/
lemma quadratic_record_deficit {p:CarrierPattern 1}{R:ℕ}(r:RetainedRecord p 0 2 R) :
    r.val.deficit 0 2=1 := by
  change (2*0+2+1-2)+p.blocks.card-1+
    (∑B∈univ.erase r.val.star,(2*r.val.genus B+r.val.cusps B+B.val.card-3))=1
  rw [singleton_blocks_card,singleton_off_empty,sum_empty]
  norm_num

lemma quadratic_record_outside {p:CarrierPattern 1}{R:ℕ}(r:RetainedRecord p 0 2 R) :
    r.val.outside 2=2 :=
  first_order_outside r (by decide) (quadratic_record_deficit r).le

lemma quadratic_record_shift {p:CarrierPattern 1}{R:ℕ}(r:RetainedRecord p 0 2 R) :
    r.val.shift 0=0 := by
  have h := first_order_shift r (by decide) (quadratic_record_deficit r).le
  rw [singleton_pairs_empty,card_empty] at h
  simpa only [Nat.reduceAdd,Nat.reduceSub] using h

/-- A literal zeroed giant code. Validity is proved from the physical one-slot
pattern; neither a volume nor a desired coefficient identity is a field. -/
def quadraticRecord (p:CarrierPattern 1)(R:ℕ)(hR:1 ≤ R) : RetainedRecord p 0 2 R := by
  classical
  let S:p.Block := Classical.choice (CarrierPattern.block_nonempty_type p)
  let c:RetainedCode p R := (S,(fun _=>⟨0,by omega⟩),(fun _=>⟨0,by omega⟩))
  refine ⟨c,?_,?_,?_,?_⟩
  · rfl
  · rfl
  · intro B hB
    exact False.elim (hB (singleton_block_eq p B S))
  · change (2*0+2+1-2)+p.blocks.card-1+
      (∑B∈univ.erase S,(2*0+0+B.val.card-3)) ≤ R
    rw [singleton_blocks_card,singleton_off_empty,sum_empty]
    exact hR

lemma quadratic_record_unique {p:CarrierPattern 1}{R:ℕ}(r s:RetainedRecord p 0 2 R) : r=s :=
  first_order_record_unique r s (by decide) (quadratic_record_deficit r).le (quadratic_record_deficit s).le

end WP.V5.Spectral.QuadraticCarrierProof
