import Papers.WP.Proof.Local.CutSlot.Allocation

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.CutSlot

lemma blockUnion_eq_external {k : ℕ} (p : SlotPattern k) :
    p.blocks.biUnion id=p.externalSlots := by
  ext i
  constructor
  · intro hi
    obtain ⟨b,hb,hi⟩ := Finset.mem_biUnion.mp hi
    change i ∈ Finset.univ \ p.pairs.biUnion id
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
    intro hp
    obtain ⟨q,hq,hiq⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp (p.pair_block_disjoint q hq b hb) hiq hi
  · intro hi
    have hn : i ∉ p.pairs.biUnion id := (Finset.mem_sdiff.mp hi).2
    have hc : i ∈ p.pairs.biUnion id ∪ p.blocks.biUnion id := by rw [p.covers]; exact Finset.mem_univ i
    exact (Finset.mem_union.mp hc).resolve_left hn

/-- Total exterior degree in the exact slot pattern, not a graph budget
hypothesis. Both slots of each self-edge have already been removed. -/
lemma exterior_degree_sum {k : ℕ} (p : SlotPattern k) :
    (∑ b ∈ p.blocks, b.card)=k-2*p.selfPairs := by
  rw [←Finset.card_biUnion p.blocks_disjoint]
  change (p.blocks.biUnion id).card=_
  rw [blockUnion_eq_external,SlotProof.external_slot_card]

lemma exterior_count_pos {k : ℕ} (p : SlotPattern k) : 1 ≤ p.exteriorCount :=
  Finset.card_pos.mpr p.hasExterior

lemma slots_budget {k : ℕ} (p : SlotPattern k) : 2*p.selfPairs+p.exteriorCount ≤ k := by
  have hmin : p.exteriorCount ≤ ∑ b ∈ p.blocks, b.card := by
    calc
      p.exteriorCount = ∑ _b ∈ p.blocks, 1 := by simp [SlotPattern.exteriorCount]
      _ ≤ ∑ b ∈ p.blocks, b.card := Finset.sum_le_sum fun b hb =>
        Finset.card_pos.mpr (p.block_nonempty b hb)
  rw [exterior_degree_sum] at hmin
  have hpaired := Finset.card_le_card (Finset.subset_univ (p.pairs.biUnion id))
  rw [SlotProof.paired_slot_card] at hpaired
  simp only [Finset.card_univ,Fintype.card_fin] at hpaired
  omega

end WP.V5.Local.CutSlot
