import Papers.WP.Proof.Spectral.Huang.Raw.DeficitBookkeeping

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset

lemma pattern_components_le_slots {k:ℕ} (p:CarrierPattern k) :
    p.pairs.card+p.blocks.card≤k := by
  have hs := slot_budget p
  have hb : p.blocks.card≤∑B:p.Block,B.val.card := by
    calc
      _ = ∑_B:p.Block,1 := by simp
      _ ≤ _ := sum_le_sum (fun B _ => (p.block_nonempty B).card_pos)
  omega

lemma genus_le_ambient {k:ℕ} {p:CarrierPattern k} {g n h a:ℕ}
    (q:ComplementaryAllocation p g n h a) (B:p.Block) : q.genus B≤g := by
  have hc := pattern_components_le_slots p
  have he := q.property.2.1
  change (∑C:p.Block,q.genus C)+h+k=g+p.pairs.card+p.blocks.card at he
  have hb := single_le_sum (fun C (_:C∈univ) => Nat.zero_le (q.genus C)) (mem_univ B)
  omega

/-- On the retained sector the distinguished maximal component is genuinely
unique. No arbitrary tie choice enters a later record identity. -/
lemma retained_giant_strict {k:ℕ} {p:CarrierPattern k} {g n h a R:ℕ}
    (q:ComplementaryAllocation p g n h a) (hg:2≤g) (hst:3≤2*h+a+k)
    (hr:q.deficit≤R) (hN:2*R<ambientFactorialIndex g n)
    (B:p.Block) (hB:B≠largestBlock q) :
    q.factorialIndex B<q.factorialIndex (largestBlock q) := by
  classical
  have hs := small_factorial_budget q hg hst
  have hi := largest_deficit_identity q hg hst
  have hm : 1≤carrierComplexity h a k := by unfold carrierComplexity;omega
  have hb : 1≤p.blocks.card := p.blocks_nonempty.card_pos
  have hmB : B∈univ.erase (largestBlock q) := mem_erase.mpr ⟨hB,mem_univ _⟩
  have hsmall := single_le_sum
    (fun C (_:C∈univ.erase (largestBlock q)) => Nat.zero_le (q.factorialIndex C)) hmB
  omega

/-- Exact shifted genus / outside cusp relation for the SAME largest component.
This is the p=n+2H0-delta identity required by the independent local4.2 lemma. -/
lemma retained_shift_identity {k:ℕ} {p:CarrierPattern k} {g n h a:ℕ}
    (q:ComplementaryAllocation p g n h a) (hg:2≤g) (hst:3≤2*h+a+k) :
    2*(g-q.genus (largestBlock q))+(n-q.cusps (largestBlock q)) =
      q.deficit+(largestBlock q).val.card := by
  have hgi := genus_le_ambient q (largestBlock q)
  have hci := q.cusps_le (largestBlock q)
  have hi := largest_deficit_identity q hg hst
  have hstable := q.property.2.2 (largestBlock q)
  change 3≤2*q.genus (largestBlock q)+q.cusps (largestBlock q)+(largestBlock q).val.card at hstable
  unfold ComplementaryAllocation.factorialIndex ambientFactorialIndex at hi
  omega

lemma retained_genus_shift_bound {k:ℕ} {p:CarrierPattern k} {g n h a R:ℕ}
    (q:ComplementaryAllocation p g n h a) (hg:2≤g) (hst:3≤2*h+a+k) (hr:q.deficit≤R) :
    2*(g-q.genus (largestBlock q))≤R+k := by
  have he := retained_shift_identity q hg hst
  have hk : (largestBlock q).val.card≤k := by
    simpa only [card_univ,Fintype.card_fin] using
      card_le_card (subset_univ (largestBlock q).val)
  omega

end WP.V5.Spectral.RetainedProof
