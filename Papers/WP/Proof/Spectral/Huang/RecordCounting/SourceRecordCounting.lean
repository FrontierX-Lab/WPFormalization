import Papers.WP.Proof.Spectral.Huang.RecordCounting.RetainedRecordCardinality

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

/-- The deficit-sized alphabet bounds records from ANY larger ambient
truncation R. Their genuine coordinates are resized, not discarded. -/
theorem retained_records_bounded_deficit_card {k : ℕ} (p : CarrierPattern k) (h a R d : ℕ)
    (hst : 3 ≤ 2*h+a+k) :
    Fintype.card {r : RetainedRecord p h a R // r.val.deficit h a ≤ d} ≤
      p.blocks.card*(d+3)^(2*(p.blocks.card-1)) :=
  (Fintype.card_le_of_injective _ (resizeRecord_injective d hst)).trans
    (retained_record_card_bound_exact p h a d)

/-- Literal source b(delta+3)^(2(b-1)) for a fixed actual deficit, with no
genus/n dependence and no relation between delta and ambient truncation R. -/
theorem retained_records_exact_deficit_card {k : ℕ} (p : CarrierPattern k) (h a R d : ℕ)
    (hst : 3 ≤ 2*h+a+k) :
    Fintype.card {r : RetainedRecord p h a R // r.val.deficit h a=d} ≤
      p.blocks.card*(d+3)^(2*(p.blocks.card-1)) := by
  classical
  let f : {r : RetainedRecord p h a R // r.val.deficit h a=d} →
      {r : RetainedRecord p h a R // r.val.deficit h a ≤ d} :=
    fun r => ⟨r.val, by rw [r.property]⟩
  have hf : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    exact congrArg (fun z : {r : RetainedRecord p h a R // r.val.deficit h a ≤ d} => z.val) hrs
  exact (Fintype.card_le_of_injective f hf).trans (retained_records_bounded_deficit_card p h a R d hst)

/-- Omitting unavailable ambient cusp allocations only decreases the same
fixed-deficit count; no n-dependent recording factor is introduced. -/
theorem available_retained_records_exact_deficit_card {k : ℕ} (p : CarrierPattern k)
    (h a R d n : ℕ) (hst : 3 ≤ 2*h+a+k) :
    Fintype.card {r : RetainedRecord p h a R // r.val.deficit h a=d ∧ r.val.outside a ≤ n} ≤
      p.blocks.card*(d+3)^(2*(p.blocks.card-1)) := by
  classical
  let f : {r : RetainedRecord p h a R // r.val.deficit h a=d ∧ r.val.outside a ≤ n} →
      {r : RetainedRecord p h a R // r.val.deficit h a=d} := fun r => ⟨r.val, r.property.1⟩
  have hf : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    exact congrArg (fun z : {r : RetainedRecord p h a R // r.val.deficit h a=d} => z.val) hrs
  exact (Fintype.card_le_of_injective f hf).trans (retained_records_exact_deficit_card p h a R d hst)

end WP.V5.Spectral.RetainedProof
