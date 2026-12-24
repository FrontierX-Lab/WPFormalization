import Papers.WP.Proof.Spectral.Huang.Records.RecordBudgets

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset

lemma record_coordinates_le_deficit {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (B : p.Block) :
    r.val.genus B ≤ r.val.deficit h a+2 ∧ r.val.cusps B ≤ r.val.deficit h a+2 := by
  classical
  by_cases hB : B=r.val.star
  · subst B
    rw [r.property.1, r.property.2.1]
    omega
  · have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity; omega
    have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
    have hdef := record_deficit_add r hst
    have hterm : 2*r.val.genus B+r.val.cusps B+B.val.card-3 ≤
        ∑ C ∈ univ.erase r.val.star, (2*r.val.genus C+r.val.cusps C+C.val.card-3) :=
      single_le_sum (f := fun C : p.Block => 2*r.val.genus C+r.val.cusps C+C.val.card-3)
        (fun C _hC => Nat.zero_le _) (mem_erase.mpr ⟨hB, mem_univ B⟩)
    have hstable := r.property.2.2.1 B hB
    have hk : 1 ≤ B.val.card := (p.block_nonempty B).card_pos
    omega

lemma retained_record_ext {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r s : RetainedRecord p h a R) (hstar : r.val.star=s.val.star)
    (hgenus : ∀ B, r.val.genus B=s.val.genus B) (hcusps : ∀ B, r.val.cusps B=s.val.cusps B) : r=s := by
  apply Subtype.ext
  apply Prod.ext hstar
  apply Prod.ext
  · funext B
    apply Fin.ext
    exact hgenus B
  · funext B
    apply Fin.ext
    exact hcusps B

/-- Literal resizing of the finite recording alphabet, preserving every
recorded topological coordinate. Deficit supplies its true range bound. -/
def resizeRecordCode {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) : RetainedCode p d :=
  (r.val.star,
    (fun B => ⟨r.val.genus B, by have h := (record_coordinates_le_deficit r hst B).1; omega⟩),
    (fun B => ⟨r.val.cusps B, by have h := (record_coordinates_le_deficit r hst B).2; omega⟩))

lemma resizeRecordCode_star {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) :
    (resizeRecordCode r d hst hd).star=r.val.star := rfl

lemma resizeRecordCode_genus {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) (B : p.Block) :
    (resizeRecordCode r d hst hd).genus B=r.val.genus B := rfl

lemma resizeRecordCode_cusps {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) (B : p.Block) :
    (resizeRecordCode r d hst hd).cusps B=r.val.cusps B := rfl

lemma resizeRecordCode_deficit {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) :
    (resizeRecordCode r d hst hd).deficit h a=r.val.deficit h a := rfl

def resizeRecord {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (d : ℕ) (hst : 3 ≤ 2*h+a+k) (hd : r.val.deficit h a ≤ d) :
    RetainedRecord p h a d :=
  ⟨resizeRecordCode r d hst hd,
    r.property.1, r.property.2.1, r.property.2.2.1, hd⟩

lemma resizeRecord_injective {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (d : ℕ) (hst : 3 ≤ 2*h+a+k) :
    Function.Injective (fun r : {r : RetainedRecord p h a R // r.val.deficit h a ≤ d} =>
      resizeRecord r.val d hst r.property) := by
  intro r s hrs
  apply Subtype.ext
  apply retained_record_ext r.val s.val
  · exact congrArg (fun z : RetainedRecord p h a d => z.val.star) hrs
  · intro B
    exact congrArg (fun z : RetainedRecord p h a d => z.val.genus B) hrs
  · intro B
    exact congrArg (fun z : RetainedRecord p h a d => z.val.cusps B) hrs

end WP.V5.Spectral.RetainedProof
