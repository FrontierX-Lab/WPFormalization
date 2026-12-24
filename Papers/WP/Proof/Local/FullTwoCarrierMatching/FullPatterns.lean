import Papers.WP.Proof.Local.SourcePositiveOrthant.FullPatterns
import Papers.WP.Proof.Local.CutSlot.Pattern

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(lab:Fin k≃CarrierSide D c)

/-- The SAME original actual incidence pattern in the existing full source
inventory, now including the empty-exterior branch at finite genus. Only
the obsolete nonempty-partition requirement is absent from its target type. -/
def completePattern:FullSlotPattern k where
  pairs := pairs D c lab
  blocks := blocks D c lab
  pair_card s hs := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact pairFiber_card D c lab e he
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

/-- Every nonempty-exterior result agrees with the original genuine decoder;
there is no alternate owner or changed slot convention on the old branch. -/
theorem completePattern_of_exterior (he:∃i:Fin k,oppositeVertex D c lab i≠c):
    completePattern D c lab=FullSlotPattern.ofExterior (toSlotPattern D c lab he) := by
  exact FullSlotPattern.ext _ _ rfl rfl

/-- The full pattern has an exterior block precisely when an actual
original labelled side has a distinct opposite vertex. -/
theorem completePattern_exterior_iff:
    (completePattern D c lab).blocks.Nonempty↔∃i:Fin k,oppositeVertex D c lab i≠c := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨v,hv,hEq⟩:=Finset.mem_image.mp hb
    obtain ⟨hvne,⟨i,hi⟩⟩:=(mem_outsideVertices D c lab v).mp hv
    exact ⟨i,fun h=>hvne (((mem_outerFiber D c lab v i).mp hi).symm.trans h)⟩
  · intro he
    rw [completePattern_of_exterior D c lab he]
    exact (toSlotPattern D c lab he).hasExterior

end WP.V5.Stage1.FullJointMatching
