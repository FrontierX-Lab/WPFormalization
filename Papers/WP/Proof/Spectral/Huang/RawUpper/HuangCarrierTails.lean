import Papers.WP.Proof.External.WeilPeterssonGeometry
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic

/-! The literal complementary-volume sums of Huang (2.7), used in v5 Appendix H.
Slots paired to one another are retained. Exterior blocks are unordered sets of slots,
so no artificial b! multiplicity is introduced. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
universe u v
namespace WP.V5.Spectral
open WP.External MeasureTheory Finset

def ValidCarrierPattern {k : ℕ}
    (q : Finset (Finset (Fin k)) × Finset (Finset (Fin k))) : Prop :=
  (∀ A ∈ q.1, A.card = 2) ∧
  (∀ B ∈ q.2, B.Nonempty) ∧ q.2.Nonempty ∧
  (∀ A ∈ q.1, ∀ B ∈ q.1, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ q.2, ∀ B ∈ q.2, A ≠ B → Disjoint A B) ∧
  (∀ A ∈ q.1, ∀ B ∈ q.2, Disjoint A B) ∧
  q.1.biUnion id ∪ q.2.biUnion id = univ

abbrev CarrierPattern (k : ℕ) : Type :=
  {q : Finset (Finset (Fin k)) × Finset (Finset (Fin k)) // ValidCarrierPattern q}

instance carrierPatternFintype (k : ℕ) : Fintype (CarrierPattern k) := Fintype.ofFinite _

namespace CarrierPattern
def pairs {k : ℕ} (p : CarrierPattern k) : Finset (Finset (Fin k)) := p.val.1
def blocks {k : ℕ} (p : CarrierPattern k) : Finset (Finset (Fin k)) := p.val.2
abbrev Block {k : ℕ} (p : CarrierPattern k) : Type := {B : Finset (Fin k) // B ∈ p.blocks}

lemma pairs_card {k : ℕ} (p : CarrierPattern k) {A : Finset (Fin k)} (hA : A ∈ p.pairs) :
    A.card = 2 := p.property.1 A hA

lemma block_nonempty {k : ℕ} (p : CarrierPattern k) (B : p.Block) : B.val.Nonempty :=
  p.property.2.1 B.val B.property

lemma blocks_nonempty {k : ℕ} (p : CarrierPattern k) : p.blocks.Nonempty := p.property.2.2.1

instance block_nonempty_type {k : ℕ} (p : CarrierPattern k) : Nonempty p.Block := by
  obtain ⟨B,hB⟩ := p.blocks_nonempty
  exact ⟨⟨B,hB⟩⟩
end CarrierPattern

/-- Euler and cusp identities are imposed before evaluating any volume.
The inequality 3≤2g+a+k includes the terminal stable types (0,3) and (1,1). -/
def ValidComplementaryAllocation {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ : ℕ)
    (q : (p.Block → ℕ) × (p.Block → ℕ)) : Prop :=
  (∑ B : p.Block, q.2 B) + a₀ = n ∧
  (∑ B : p.Block, q.1 B) + h₀ + k = g + p.pairs.card + p.blocks.card ∧
  ∀ B : p.Block, 3 ≤ 2 * q.1 B + q.2 B + B.val.card

abbrev ComplementaryAllocation {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ : ℕ) : Type :=
  {q : (p.Block → ℕ) × (p.Block → ℕ) // ValidComplementaryAllocation p g n h₀ a₀ q}

namespace ComplementaryAllocation
def genus {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) : ℕ := q.val.1 B
def cusps {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) : ℕ := q.val.2 B

lemma genus_le {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) :
    q.genus B ≤ g + p.pairs.card + p.blocks.card := by
  have h := single_le_sum (fun C _hC => Nat.zero_le (q.genus C)) (mem_univ B)
  have he := q.property.2.1
  change (∑ C : p.Block, q.genus C) + h₀ + k = _ at he
  omega

lemma cusps_le {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) : q.cusps B ≤ n := by
  have h := single_le_sum (fun C _hC => Nat.zero_le (q.cusps C)) (mem_univ B)
  have he := q.property.1
  change (∑ C : p.Block, q.cusps C) + a₀ = n at he
  omega

def finiteCode {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) :
    (p.Block → Fin (g + p.pairs.card + p.blocks.card + 1)) × (p.Block → Fin (n + 1)) :=
  ⟨fun B => ⟨q.genus B, Nat.lt_succ_of_le (q.genus_le B)⟩,
    fun B => ⟨q.cusps B, Nat.lt_succ_of_le (q.cusps_le B)⟩⟩

lemma finiteCode_injective {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ} :
    Function.Injective (finiteCode (p := p) (g := g) (n := n) (h₀ := h₀) (a₀ := a₀)) := by
  intro q r h
  apply Subtype.ext
  apply Prod.ext
  · funext B
    exact congrArg (fun x => (x.1 B).val) h
  · funext B
    exact congrArg (fun x => (x.2 B).val) h

instance finite {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ : ℕ) :
    Finite (ComplementaryAllocation p g n h₀ a₀) := Finite.of_injective _ finiteCode_injective

instance fintype {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ : ℕ) :
    Fintype (ComplementaryAllocation p g n h₀ a₀) := Fintype.ofFinite _

def factorialIndex {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (B : p.Block) : ℕ :=
  2 * q.genus B + q.cusps B + B.val.card - 3

def deficit {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) : ℕ :=
  (2 * g + n - 3) - univ.sup q.factorialIndex

def labeledWeight {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) : ℝ :=
  (n.factorial : ℝ) / ((a₀.factorial : ℝ) * ∏ B : p.Block, (q.cusps B).factorial) *
    (cuspVolume G h₀ (a₀ + k) *
      ∏ B : p.Block, cuspVolume G (q.genus B) (q.cusps B + B.val.card)) / cuspVolume G g n

lemma labeledWeight_nonneg {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) : 0 ≤ q.labeledWeight G := by
  unfold labeledWeight cuspVolume wpVolume
  positivity
end ComplementaryAllocation

def patternTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R : ℕ) : ℝ :=
  ∑ q : ComplementaryAllocation p g n h₀ a₀,
    if R + 1 ≤ q.deficit then q.labeledWeight G else 0

def complementaryVolumeTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n h₀ a₀ k R : ℕ) : ℝ := ∑ p : CarrierPattern k, patternTail G p g n h₀ a₀ R

def patternNearTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ) : ℝ :=
  ∑ q : ComplementaryAllocation p g n h₀ a₀,
    if R + 1 ≤ q.deficit ∧ q.deficit ≤ J then q.labeledWeight G else 0

def patternDeepTail {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ) : ℝ :=
  ∑ q : ComplementaryAllocation p g n h₀ a₀,
    if R + 1 ≤ q.deficit ∧ J < q.deficit then q.labeledWeight G else 0

lemma patternTail_split {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ) :
    patternTail G p g n h₀ a₀ R = patternNearTail G p g n h₀ a₀ R J +
      patternDeepTail G p g n h₀ a₀ R J := by
  unfold patternTail patternNearTail patternDeepTail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _hq
  by_cases hR : R + 1 ≤ q.deficit <;> by_cases hJ : q.deficit ≤ J <;> simp [hR, hJ]

end WP.V5.Spectral
