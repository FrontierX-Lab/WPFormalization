import Papers.WP.Proof.Local.V5SlotPatterns
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The original exact e=k-sigma slot-edge identity, with no geometric or
large-genus premises added. No actual carrier realization is asserted here. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.SlotProof

lemma paired_slot_card {k : ℕ} (p : SlotPattern k) :
    (p.pairs.biUnion id).card=2*p.selfPairs := by
  change (p.pairs.biUnion (fun s => s)).card=2*p.selfPairs
  rw [Finset.card_biUnion p.pairs_disjoint]
  calc
    (∑ s ∈ p.pairs, s.card) = ∑ _s ∈ p.pairs, 2 :=
      Finset.sum_congr rfl (fun s hs => p.pair_card s hs)
    _ = 2*p.selfPairs := by simp only [Finset.sum_const,smul_eq_mul,SlotPattern.selfPairs,Nat.mul_comm]

lemma external_slot_card {k : ℕ} (p : SlotPattern k) :
    p.externalSlots.card=k-2*p.selfPairs := by
  rw [SlotPattern.externalSlots,Finset.card_sdiff_of_subset (Finset.subset_univ _),paired_slot_card]
  simp only [Finset.card_univ,Fintype.card_fin]

/-- Exact original public theorem type. No bound or identity is assumed. -/
theorem edge_count_proof {k : ℕ} (p : SlotPattern k) :
    Fintype.card p.Edge=k-p.selfPairs := by
  have hle := Finset.card_le_card (Finset.subset_univ (p.pairs.biUnion id))
  rw [paired_slot_card] at hle
  simp only [Finset.card_univ,Fintype.card_fin] at hle
  simp only [SlotPattern.Edge,Fintype.card_sum,Fintype.card_coe]
  rw [external_slot_card]
  change p.selfPairs+(k-2*p.selfPairs)=k-p.selfPairs
  omega

/-- Direct canonical replacement body, avoiding a definitions/proof import cycle. -/
theorem edge_count_inlined_proof {k : ℕ} (p : SlotPattern k) :
    Fintype.card p.Edge=k-p.selfPairs := by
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

end WP.V5.Local.SlotProof
