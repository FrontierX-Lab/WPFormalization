import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Exact finite slot records in (W.7). These are combinatorial definitions,
not a theorem that a geometric carrier realizes one of the records. -/

noncomputable section
open scoped BigOperators

namespace WP.V5.Local

/-- A partial matching of labeled slots and a partition of the remaining slots.
Each actual self-edge has two slots; each exterior block is nonempty. -/
structure SlotPattern (k : ℕ) where
  pairs : Finset (Finset (Fin k))
  blocks : Finset (Finset (Fin k))
  pair_card : ∀ p ∈ pairs, p.card = 2
  hasExterior : blocks.Nonempty
  block_nonempty : ∀ b ∈ blocks, b.Nonempty
  pairs_disjoint : (pairs : Set (Finset (Fin k))).Pairwise Disjoint
  blocks_disjoint : (blocks : Set (Finset (Fin k))).Pairwise Disjoint
  pair_block_disjoint : ∀ p ∈ pairs, ∀ b ∈ blocks, Disjoint p b
  covers : pairs.biUnion id ∪ blocks.biUnion id = Finset.univ

namespace SlotPattern
variable {k : ℕ}

/-- Number of self-pairs, denoted σ in the source. -/
def selfPairs (p : SlotPattern k) : ℕ := p.pairs.card

/-- Number of stable complementary blocks. -/
def exteriorCount (p : SlotPattern k) : ℕ := p.blocks.card

/-- Slots not self-paired: each defines one exterior edge. -/
def externalSlots (p : SlotPattern k) : Finset (Fin k) :=
  Finset.univ \ p.pairs.biUnion id

/-- Actual edges consist of one edge per self-pair and one per external slot. -/
abbrev Edge (p : SlotPattern k) := {s // s ∈ p.pairs} ⊕ {i // i ∈ p.externalSlots}

instance (p : SlotPattern k) : Fintype p.Edge := inferInstanceAs (Fintype (_ ⊕ _))

/-- Every actual twist circle occurs once in the Jacobian. -/
def twistJacobian (p : SlotPattern k) (lengths : p.Edge → ℝ) : ℝ :=
  ∏ e, lengths e

/-- A self-edge assigns its one length to both carrier slots. -/
def slotLengths (p : SlotPattern k) (lengths : p.Edge → ℝ) (i : Fin k) : ℝ := by
  classical
  exact if h : ∃ s ∈ p.pairs, i ∈ s then
    lengths (Sum.inl ⟨h.choose, h.choose_spec.1⟩)
  else lengths (Sum.inr ⟨i, by
    simp only [externalSlots, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hi
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hi
    exact h ⟨s, hs, his⟩⟩)

/-- The genus and cusp allocation constraints in the exact one-carrier formula. -/
def AdmissibleAllocation (p : SlotPattern k) (g n h₀ a : ℕ)
    (genus cusps : {b // b ∈ p.blocks} → ℕ) : Prop :=
  (∑ b, cusps b) + a = n ∧
  (∑ b, (genus b : ℤ)) =
    (g : ℤ) - h₀ - k + p.selfPairs + p.exteriorCount ∧
  ∀ b, 1 ≤ 2 * (genus b : ℤ) + cusps b + b.val.card - 2

/-- Pure combinatorial identity recording the source's e=k−σ convention.
It is a statement skeleton only; no long combinatorial proof is developed here. -/
theorem edge_count (p : SlotPattern k) : Fintype.card p.Edge = k - p.selfPairs := by
  have hPair : (p.pairs.biUnion id).card=2*p.selfPairs := by
    change (p.pairs.biUnion (fun s => s)).card=2*p.selfPairs
    rw [Finset.card_biUnion p.pairs_disjoint]
    calc
      (∑ s ∈ p.pairs, s.card) = ∑ _s ∈ p.pairs, 2 :=
        Finset.sum_congr rfl (fun s hs => p.pair_card s hs)
      _ = 2*p.selfPairs := by
        simp only [Finset.sum_const,smul_eq_mul,SlotPattern.selfPairs,Nat.mul_comm]
  have hExt : p.externalSlots.card=k-2*p.selfPairs := by
    rw [SlotPattern.externalSlots,Finset.card_sdiff_of_subset (Finset.subset_univ _),hPair]
    simp only [Finset.card_univ,Fintype.card_fin]
  have hle := Finset.card_le_card (Finset.subset_univ (p.pairs.biUnion id))
  rw [hPair] at hle
  simp only [Finset.card_univ,Fintype.card_fin] at hle
  simp only [SlotPattern.Edge,Fintype.card_sum,Fintype.card_coe]
  rw [hExt]
  change p.selfPairs+(k-2*p.selfPairs)=k-p.selfPairs
  omega

end SlotPattern
end WP.V5.Local
