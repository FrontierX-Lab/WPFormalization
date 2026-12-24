import Papers.WP.Proof.Local.CutSlot.Pattern

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

lemma pairFiber_injOn : Set.InjOn (pairFiber D c lab) (selfEdges D c) := by
  intro e he f hf hEq
  have hn : (pairFiber D c lab e).Nonempty := Finset.card_pos.mp (by rw [pairFiber_card D c lab e he]; omega)
  obtain ⟨i,hi⟩ := hn
  have hj : i ∈ pairFiber D c lab f := hEq ▸ hi
  exact ((mem_pairFiber D c lab e i).mp hi).symm.trans ((mem_pairFiber D c lab f i).mp hj)

lemma outerFiber_injOn : Set.InjOn (outerFiber D c lab) (outsideVertices D c lab) := by
  intro v hv w hw hEq
  obtain ⟨i,hi⟩ := ((mem_outsideVertices D c lab v).mp hv).2
  have hj : i ∈ outerFiber D c lab w := hEq ▸ hi
  exact ((mem_outerFiber D c lab v i).mp hi).symm.trans ((mem_outerFiber D c lab w i).mp hj)

def selfPairEquiv : {e // e ∈ selfEdges D c} ≃ {s // s ∈ pairs D c lab} :=
  Equiv.ofBijective (fun e => ⟨pairFiber D c lab e.val,Finset.mem_image.mpr ⟨e.val,e.property,rfl⟩⟩)
    ⟨by
      intro e f he
      apply Subtype.ext
      exact pairFiber_injOn D c lab e.property f.property (congrArg Subtype.val he),by
      rintro ⟨s,hs⟩
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
      exact ⟨⟨e,he⟩,rfl⟩⟩

def outsideBlockEquiv : {v // v ∈ outsideVertices D c lab} ≃ {s // s ∈ blocks D c lab} :=
  Equiv.ofBijective (fun v => ⟨outerFiber D c lab v.val,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩)
    ⟨by
      intro v w he
      apply Subtype.ext
      exact outerFiber_injOn D c lab v.property w.property (congrArg Subtype.val he),by
      rintro ⟨s,hs⟩
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
      exact ⟨⟨v,hv⟩,rfl⟩⟩

lemma selfPairs_eq (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c) :
    (toSlotPattern D c lab hExterior).selfPairs=(selfEdges D c).card := by
  exact Finset.card_image_of_injOn (pairFiber_injOn D c lab)

lemma exteriorCount_eq (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c) :
    (toSlotPattern D c lab hExterior).exteriorCount=(outsideVertices D c lab).card := by
  exact Finset.card_image_of_injOn (outerFiber_injOn D c lab)

lemma mem_pairs_union (i : Fin k) : i ∈ (pairs D c lab).biUnion id ↔ oppositeVertex D c lab i=c := by
  constructor
  · intro hi
    obtain ⟨s,hs,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact pairFiber_opposite D c lab e he i hi
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨pairFiber D c lab (edgeOf D c lab i),
      Finset.mem_image.mpr ⟨edgeOf D c lab i,(self_edge_iff D c lab i).mpr hi,rfl⟩,
      (mem_pairFiber D c lab _ i).mpr rfl⟩

lemma mem_externalSlots (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c) (i : Fin k) :
    i ∈ (toSlotPattern D c lab hExterior).externalSlots ↔ oppositeVertex D c lab i ≠ c := by
  change i ∈ Finset.univ \ (pairs D c lab).biUnion id ↔ _
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,mem_pairs_union]

end WP.V5.Local.CutSlot
