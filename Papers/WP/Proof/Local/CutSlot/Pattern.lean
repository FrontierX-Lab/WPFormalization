import Papers.WP.Proof.Local.CutSlot.Fibers

noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

/-- Exact slot record from actual two-sided cut incidence. An exterior side
is explicitly required here; its eventual large-g geometric producer is
separate. No such property is asserted for every finite-surface carrier. -/
def toSlotPattern (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c) : SlotPattern k where
  pairs := pairs D c lab
  blocks := blocks D c lab
  pair_card s hs := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact pairFiber_card D c lab e he
  hasExterior := by
    obtain ⟨i,hi⟩ := hExterior
    refine ⟨outerFiber D c lab (oppositeVertex D c lab i),Finset.mem_image.mpr ?_⟩
    exact ⟨oppositeVertex D c lab i,(mem_outsideVertices D c lab _).mpr
      ⟨hi,⟨i,(mem_outerFiber D c lab _ i).mpr rfl⟩⟩,rfl⟩
  block_nonempty s hs := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    exact ((mem_outsideVertices D c lab v).mp hv).2
  pairs_disjoint := by
    intro u hu v hv hne
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
    exact pairFiber_disjoint D c lab e f (fun hef => hne (congrArg (pairFiber D c lab) hef))
  blocks_disjoint := by
    intro u hu v hv hne
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
    exact outerFiber_disjoint D c lab e f (fun hef => hne (congrArg (outerFiber D c lab) hef))
  pair_block_disjoint := by
    intro u hu v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((mem_outsideVertices D c lab w).mp hw).1
      (((mem_outerFiber D c lab w i).mp hj).symm.trans (pairFiber_opposite D c lab e he i hi))
  covers := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    by_cases hi : oppositeVertex D c lab i=c
    · left
      refine Finset.mem_biUnion.mpr ⟨pairFiber D c lab (edgeOf D c lab i),?_,?_⟩
      · exact Finset.mem_image.mpr ⟨edgeOf D c lab i,(self_edge_iff D c lab i).mpr hi,rfl⟩
      · exact (mem_pairFiber D c lab _ i).mpr rfl
    · right
      refine Finset.mem_biUnion.mpr ⟨outerFiber D c lab (oppositeVertex D c lab i),?_,?_⟩
      · exact Finset.mem_image.mpr ⟨oppositeVertex D c lab i,
          (mem_outsideVertices D c lab _).mpr ⟨hi,⟨i,(mem_outerFiber D c lab _ i).mpr rfl⟩⟩,rfl⟩
      · exact (mem_outerFiber D c lab _ i).mpr rfl

end WP.V5.Local.CutSlot
