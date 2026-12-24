import Papers.WP.Proof.Spectral.Huang.Records.RetainedEuler

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.V5.Spectral.RawFollowup Finset
attribute [local instance] Classical.propDecidable

/-- Finite genus- and cusp-independent recording alphabet. Only the giant
block and the other components' bounded topology are recorded. -/
abbrev RetainedCode {k : ℕ} (p : CarrierPattern k) (R : ℕ) :=
  p.Block × (p.Block → Fin (R+3)) × (p.Block → Fin (R+3))

namespace RetainedCode
variable {k : ℕ} {p : CarrierPattern k} {R : ℕ}
def star (c : RetainedCode p R) : p.Block := c.1
def genus (c : RetainedCode p R) (B : p.Block) : ℕ := (c.2.1 B).val
def cusps (c : RetainedCode p R) (B : p.Block) : ℕ := (c.2.2 B).val

def deficit (c : RetainedCode p R) (h a : ℕ) : ℕ :=
  carrierComplexity h a k+p.blocks.card-1+
    ∑B∈univ.erase c.star,(2*c.genus B+c.cusps B+B.val.card-3)

def outside (c : RetainedCode p R) (a : ℕ) : ℕ := a+∑B:p.Block,c.cusps B

def shift (c : RetainedCode p R) (h : ℕ) : ℕ :=
  h+k+(∑B:p.Block,c.genus B)-(p.pairs.card+p.blocks.card)
end RetainedCode

/-- Validity contains only the small stable component data and a finite
complexity budget. It contains no volume, retained identity or error bound. -/
def ValidRetainedCode {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) (c : RetainedCode p R) : Prop :=
  c.genus c.star=0 ∧ c.cusps c.star=0 ∧
    (∀B:p.Block,B≠c.star → 3 ≤ 2*c.genus B+c.cusps B+B.val.card) ∧ c.deficit h a ≤ R

abbrev RetainedRecord {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) :=
  {c : RetainedCode p R // ValidRetainedCode p h a R c}

instance retainedRecordFintype {k : ℕ} (p : CarrierPattern k) (h a R : ℕ) :
    Fintype (RetainedRecord p h a R) := Fintype.ofFinite _

/-- Extraction is literal recording of the actual allocation, with the giant
entries zeroed rather than stored as growing parameters. -/
def extractCode {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : RetainedCode p R :=
  (largestBlock q,
    (fun B => if hb : B=largestBlock q then ⟨0,by omega⟩ else
      ⟨q.genus B,by have hh := (small_parameters_bound q hg hst B hb).1;omega⟩),
    (fun B => if hb : B=largestBlock q then ⟨0,by omega⟩ else
      ⟨q.cusps B,by have hh := (small_parameters_bound q hg hst B hb).2;omega⟩))

lemma extractCode_star {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (extractCode q hg hst hr).star=largestBlock q := rfl

lemma extractCode_genus {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) (B : p.Block) (hb : B≠largestBlock q) :
    (extractCode q hg hst hr).genus B=q.genus B := by
  simp only [RetainedCode.genus,extractCode,dite_eq_right hb]

lemma extractCode_cusps {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) (B : p.Block) (hb : B≠largestBlock q) :
    (extractCode q hg hst hr).cusps B=q.cusps B := by
  simp only [RetainedCode.cusps,extractCode,dite_eq_right hb]

lemma extractCode_deficit {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (extractCode q hg hst hr).deficit h a=q.deficit := by
  have hs := small_factorial_budget q hg hst
  have hm : 1 ≤ carrierComplexity h a k := by unfold carrierComplexity;omega
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have he : (∑B∈univ.erase (largestBlock q),
      (2*(extractCode q hg hst hr).genus B+(extractCode q hg hst hr).cusps B+B.val.card-3)) =
      ∑B∈univ.erase (largestBlock q),q.factorialIndex B := by
    apply sum_congr rfl
    intro B hB
    have hne : B≠largestBlock q := (mem_erase.mp hB).1
    rw [extractCode_genus q hg hst hr B hne,extractCode_cusps q hg hst hr B hne]
    rfl
  unfold RetainedCode.deficit
  rw [extractCode_star,he]
  omega

lemma extractCode_valid {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : ValidRetainedCode p h a R (extractCode q hg hst hr) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [RetainedCode.genus,RetainedCode.star,extractCode,↓reduceDIte]
  · simp only [RetainedCode.cusps,RetainedCode.star,extractCode,↓reduceDIte]
  · intro B hB
    rw [extractCode_star] at hB
    rw [extractCode_genus q hg hst hr B hB,extractCode_cusps q hg hst hr B hB]
    exact q.property.2.2 B
  · rw [extractCode_deficit]
    exact hr

def extractRecord {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : RetainedRecord p h a R :=
  ⟨extractCode q hg hst hr,extractCode_valid q hg hst hr⟩

lemma extractCode_genus_sum {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (∑B:p.Block,(extractCode q hg hst hr).genus B) =
      ∑B∈univ.erase (largestBlock q),q.genus B := by
  classical
  rw [←sum_erase_add univ _ (mem_univ (largestBlock q))]
  have hz : (extractCode q hg hst hr).genus (largestBlock q)=0 := by
    simp only [RetainedCode.genus,extractCode,↓reduceDIte]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro B hB
  exact extractCode_genus q hg hst hr B (mem_erase.mp hB).1

lemma extractCode_cusps_sum {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (∑B:p.Block,(extractCode q hg hst hr).cusps B) =
      ∑B∈univ.erase (largestBlock q),q.cusps B := by
  classical
  rw [←sum_erase_add univ _ (mem_univ (largestBlock q))]
  have hz : (extractCode q hg hst hr).cusps (largestBlock q)=0 := by
    simp only [RetainedCode.cusps,extractCode,↓reduceDIte]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro B hB
  exact extractCode_cusps q hg hst hr B (mem_erase.mp hB).1

lemma extractCode_outside {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (extractCode q hg hst hr).outside a=n-q.cusps (largestBlock q) := by
  classical
  unfold RetainedCode.outside
  rw [extractCode_cusps_sum]
  have hs := sum_erase_add univ q.cusps (mem_univ (largestBlock q))
  have he := q.property.1
  change (∑B:p.Block,q.cusps B)+a=n at he
  omega

lemma extractCode_shift {k : ℕ} {p : CarrierPattern k} {g n h a R : ℕ}
    (q : ComplementaryAllocation p g n h a) (hg : 2 ≤ g) (hst : 3 ≤ 2*h+a+k)
    (hr : q.deficit ≤ R) : (extractCode q hg hst hr).shift h=g-q.genus (largestBlock q) := by
  classical
  unfold RetainedCode.shift
  rw [extractCode_genus_sum]
  have hs := sum_erase_add univ q.genus (mem_univ (largestBlock q))
  have he := q.property.2.1
  change (∑B:p.Block,q.genus B)+h+k=g+p.pairs.card+p.blocks.card at he
  have hgi := genus_le_ambient q (largestBlock q)
  omega

end WP.V5.Spectral.RetainedProof
