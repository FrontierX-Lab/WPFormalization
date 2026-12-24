import Papers.WP.Proof.Spectral.Huang.Records.RecordIdentities

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

lemma sum_replace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι→ℕ) (i : ι) (z : ℕ) (hi : f i=0) :
    (∑j:ι,if j=i then z else f j)=(∑j:ι,f j)+z := by
  classical
  have he : (∑j∈univ.erase i,if j=i then z else f j)=∑j∈univ.erase i,f j := by
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  have hs := sum_erase_add univ (fun j => if j=i then z else f j) (mem_univ i)
  rw [he,ite_eq_left rfl] at hs
  have hf := sum_erase_add univ f (mem_univ i)
  rw [hi,add_zero] at hf
  omega

def reconstructedGenus {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (g : ℕ) (B : p.Block) : ℕ :=
  if B=c.val.star then g-c.val.shift h else c.val.genus B

def reconstructedCusps {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (n : ℕ) (B : p.Block) : ℕ :=
  if B=c.val.star then n-c.val.outside a else c.val.cusps B

/-- Actual Euler-valid complementary allocation reconstructed from the finite
small-component record. Availability is tested before any volume is evaluated. -/
def reconstruct {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) :
    ComplementaryAllocation p g n h a := by
  refine ⟨(reconstructedGenus c g,reconstructedCusps c n),?_,?_,?_⟩
  · change (∑B:p.Block,reconstructedCusps c n B)+a=n
    rw [show (∑B:p.Block,reconstructedCusps c n B)=(∑B:p.Block,c.val.cusps B)+(n-c.val.outside a) from
      sum_replace_zero c.val.cusps c.val.star _ c.property.2.1]
    unfold RetainedCode.outside at hn ⊢
    omega
  · change (∑B:p.Block,reconstructedGenus c g B)+h+k=g+p.pairs.card+p.blocks.card
    rw [show (∑B:p.Block,reconstructedGenus c g B)=(∑B:p.Block,c.val.genus B)+(g-c.val.shift h) from
      sum_replace_zero c.val.genus c.val.star _ c.property.1]
    have hs := record_shift_add c.val h
    omega
  · intro B
    change 3 ≤ 2*reconstructedGenus c g B+reconstructedCusps c n B+B.val.card
    by_cases hb : B=c.val.star
    · rw [reconstructedGenus,reconstructedCusps,ite_eq_left hb,ite_eq_left hb]
      omega
    · rw [reconstructedGenus,reconstructedCusps,ite_eq_right hb,ite_eq_right hb]
      exact c.property.2.2.1 B hb

lemma reconstruct_giant_index {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n) :
    (reconstruct c g n hg hn).factorialIndex c.val.star+c.val.deficit h a=ambientFactorialIndex g n := by
  have he := record_shift_outside_identity c hst
  change (2*reconstructedGenus c g c.val.star+reconstructedCusps c n c.val.star+c.val.star.val.card-3)+
    c.val.deficit h a=2*g+n-3
  rw [reconstructedGenus,reconstructedCusps,ite_eq_left rfl,ite_eq_left rfl]
  omega

lemma record_small_index_le_deficit {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (B : p.Block) (hb : B≠c.val.star) :
    2*c.val.genus B+c.val.cusps B+B.val.card-3 ≤ c.val.deficit h a := by
  classical
  have he := record_deficit_add c hst
  have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity;omega
  have hc : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hB : B∈univ.erase c.val.star := mem_erase.mpr ⟨hb,mem_univ _⟩
  have hs := single_le_sum (fun C (_:C∈univ.erase c.val.star) =>
    Nat.zero_le (2*c.val.genus C+c.val.cusps C+C.val.card-3)) hB
  omega

lemma reconstruct_largest {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n)
    (hN : 2*R<ambientFactorialIndex g n) :
    largestBlock (reconstruct c g n hg hn)=c.val.star := by
  classical
  let q := reconstruct c g n hg hn
  have hi := reconstruct_giant_index c hst g n hg hn
  have hr := c.property.2.2.2
  have hs : q.factorialIndex c.val.star≤q.factorialIndex (largestBlock q) := by
    rw [←largestBlock_sup q]
    exact le_sup (mem_univ _)
  by_contra hb
  have hb' : largestBlock q≠c.val.star := hb
  have hsmall := record_small_index_le_deficit c hst (largestBlock q) hb'
  change 2*c.val.genus (largestBlock q)+c.val.cusps (largestBlock q)+(largestBlock q).val.card-3 ≤ _ at hsmall
  have hqsmall : q.factorialIndex (largestBlock q)≤c.val.deficit h a := by
    change 2*reconstructedGenus c g (largestBlock q)+reconstructedCusps c n (largestBlock q)+
      (largestBlock q).val.card-3 ≤ _
    rw [reconstructedGenus,reconstructedCusps,ite_eq_right hb',ite_eq_right hb']
    exact hsmall
  change q.factorialIndex c.val.star+c.val.deficit h a=ambientFactorialIndex g n at hi
  omega

lemma reconstruct_deficit {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (c : RetainedRecord p h a R) (hst : 3 ≤ 2*h+a+k) (g n : ℕ)
    (hg : c.val.shift h+2 ≤ g) (hn : c.val.outside a ≤ n)
    (hN : 2*R<ambientFactorialIndex g n) :
    (reconstruct c g n hg hn).deficit=c.val.deficit h a := by
  have hi := reconstruct_giant_index c hst g n hg hn
  have he := largest_deficit_identity (reconstruct c g n hg hn) (by omega) hst
  rw [reconstruct_largest c hst g n hg hn hN] at he
  omega

end WP.V5.Spectral.RetainedProof
