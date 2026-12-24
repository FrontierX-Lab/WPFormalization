import Papers.WP.Proof.Spectral.Huang.Records.RecordReconstruction

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

lemma reconstruct_extract {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) (hg' : (extractCode q hg hst hr).shift h+2 ≤ g)
    (hn : (extractCode q hg hst hr).outside a ≤ n) :
    reconstruct (extractRecord q hg hst hr) g n hg' hn=q := by
  apply Subtype.ext
  apply Prod.ext
  · funext B
    change reconstructedGenus (extractRecord q hg hst hr) g B=q.genus B
    unfold reconstructedGenus
    change (if B=largestBlock q then g-(extractCode q hg hst hr).shift h else
      (extractCode q hg hst hr).genus B)=q.genus B
    by_cases hb : B=largestBlock q
    · rw [ite_eq_left hb,extractCode_shift]
      subst B
      exact Nat.sub_sub_self (genus_le_ambient q (largestBlock q))
    · rw [ite_eq_right hb,extractCode_genus q hg hst hr B hb]
  · funext B
    change reconstructedCusps (extractRecord q hg hst hr) n B=q.cusps B
    unfold reconstructedCusps
    change (if B=largestBlock q then n-(extractCode q hg hst hr).outside a else
      (extractCode q hg hst hr).cusps B)=q.cusps B
    by_cases hb : B=largestBlock q
    · rw [ite_eq_left hb,extractCode_outside]
      subst B
      exact Nat.sub_sub_self (q.cusps_le (largestBlock q))
    · rw [ite_eq_right hb,extractCode_cusps q hg hst hr B hb]

lemma extract_reconstruct {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n)
    (hN : 2*R<ambientFactorialIndex g n) :
    extractRecord (reconstruct c g n hg hn) (by omega) hst
      (by rw [reconstruct_deficit c hst g n hg hn hN];exact c.property.2.2.2)=c := by
  classical
  let q := reconstruct c g n hg hn
  have hstar : largestBlock q=c.val.star := reconstruct_largest c hst g n hg hn hN
  have hr : q.deficit ≤ R := by
    rw [reconstruct_deficit c hst g n hg hn hN]
    exact c.property.2.2.2
  apply Subtype.ext
  change extractCode q (by omega) hst hr=c.val
  apply Prod.ext
  · exact hstar
  · apply Prod.ext
    · funext B
      apply Fin.ext
      change (extractCode q (by omega) hst hr).genus B=c.val.genus B
      by_cases hb : B=c.val.star
      · subst B
        rw [←hstar]
        exact (extractCode_valid q (by omega) hst hr).1.trans (by rw [hstar];exact c.property.1.symm)
      · rw [extractCode_genus q (by omega) hst hr B (by rwa [hstar])]
        change reconstructedGenus c g B=c.val.genus B
        exact ite_eq_right hb
    · funext B
      apply Fin.ext
      change (extractCode q (by omega) hst hr).cusps B=c.val.cusps B
      by_cases hb : B=c.val.star
      · subst B
        rw [←hstar]
        exact (extractCode_valid q (by omega) hst hr).2.1.trans (by rw [hstar];exact c.property.2.1.symm)
      · rw [extractCode_cusps q (by omega) hst hr B (by rwa [hstar])]
        change reconstructedCusps c n B=c.val.cusps B
        exact ite_eq_right hb

/-- Actual retained allocations and available finite records are equivalent.
The alphabet is independent of g,n; n only decides availability. The sole genus
conditions are ordinary reconstruction and unique-giant numeric budgets. -/
def retainedEquiv {k : ℕ} (p : CarrierPattern k) (g n h a R : ℕ)
    (hst : 3 ≤ 2*h+a+k) (hg : R+3 ≤ g) (hN : 2*R<ambientFactorialIndex g n) :
    {q : ComplementaryAllocation p g n h a // q.deficit ≤ R} ≃
      {c : RetainedRecord p h a R // c.val.outside a ≤ n} where
  toFun q := ⟨extractRecord q.val (by omega) hst q.property,by
    change (extractCode q.val (by omega) hst q.property).outside a ≤ n
    rw [extractCode_outside]
    omega⟩
  invFun c := ⟨reconstruct c.val g n
    (by have hh := record_shift_le_order c.val hst;omega) c.property,by
    rw [reconstruct_deficit c.val hst g n _ c.property hN]
    exact c.val.property.2.2.2⟩
  left_inv q := by
    apply Subtype.ext
    exact reconstruct_extract q.val (by omega) hst q.property
      (by have hh := record_shift_le_order (extractRecord q.val (by omega) hst q.property) hst;exact Nat.le_trans (Nat.add_le_add_right hh 2) hg)
      (by rw [extractCode_outside];omega)
  right_inv c := by
    apply Subtype.ext
    exact extract_reconstruct c.val hst g n
      (by have hh := record_shift_le_order c.val hst;omega) c.property hN

end WP.V5.Spectral.RetainedProof
