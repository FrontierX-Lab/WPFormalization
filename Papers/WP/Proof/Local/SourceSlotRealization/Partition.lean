import Papers.WP.Proof.Local.CutSlot.Budgets

/-! Pure finite consequences of the ORIGINAL SlotPattern: no incidence,
geometric realization, slot equality or star bound is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.SourceSlotRealization
open Set WP.V5.Local
variable {k : ℕ} (p : SlotPattern k)

abbrev Pair := {s // s∈p.pairs}
abbrev Block := {b // b∈p.blocks}

lemma external_in_block (i : {i // i∈p.externalSlots}) : ∃ b∈p.blocks,i.val∈b := by
  apply Finset.mem_biUnion.mp
  change i.val∈p.blocks.biUnion id
  rw [CutSlot.blockUnion_eq_external]
  exact i.property

def blockOf (i : {i // i∈p.externalSlots}) : Block p :=
  ⟨(external_in_block p i).choose,(external_in_block p i).choose_spec.1⟩

lemma blockOf_mem (i : {i // i∈p.externalSlots}) : i.val∈(blockOf p i).val :=
  (external_in_block p i).choose_spec.2

lemma blockOf_eq_of_mem (i : {i // i∈p.externalSlots}) (b : Block p) (hi : i.val∈b.val) :
    blockOf p i=b := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (p.blocks_disjoint (blockOf p i).property b.property hn)
    (blockOf_mem p i) hi

lemma block_mem_external (b : Block p) {i : Fin k} (hi : i∈b.val) : i∈p.externalSlots := by
  rw [←CutSlot.blockUnion_eq_external]
  exact Finset.mem_biUnion.mpr ⟨b.val,b.property,hi⟩

lemma paired_not_external (s : Pair p) {i : Fin k} (hi : i∈s.val) : i∉p.externalSlots := by
  intro he
  exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨s.val,s.property,hi⟩)

lemma pairs_eq_of_common (s t : Pair p) {i : Fin k} (hs : i∈s.val) (ht : i∈t.val) : s=t := by
  apply Subtype.ext
  by_contra hn
  exact Finset.disjoint_left.mp (p.pairs_disjoint s.property t.property hn) hs ht

/-- Both original labelled slots of EACH loop, with no collapsing of sides. -/
def pairLab (s : Pair p) : Fin 2≃{i // i∈s.val} :=
  (s.val.equivFin.trans (Equiv.cast (congrArg Fin (p.pair_card s.val s.property)))).symm

lemma pairLab_mem (s : Pair p) (b : Fin 2) : (pairLab p s b).val∈s.val :=
  (pairLab p s b).property

lemma pairLab_injective (s : Pair p) : Function.Injective (fun b : Fin 2=>(pairLab p s b).val) := by
  intro b d he
  exact (pairLab p s).injective (Subtype.ext he)

lemma pairLab_surjective (s : Pair p) {i : Fin k} (hi : i∈s.val) :
    ∃ b : Fin 2,(pairLab p s b).val=i := by
  obtain ⟨b,hb⟩ := (pairLab p s).surjective ⟨i,hi⟩
  exact ⟨b,congrArg Subtype.val hb⟩

end WP.V5.SourceSlotRealization
