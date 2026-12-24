import Papers.WP.Proof.Local.SlotMatching.RootSides

/-! The ORIGINAL slot pattern is unchanged by physical EDGE names; loop
slots remain distinct. This supplies the other direction of nominal matching. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex
variable {n r s k:ℕ}(D:MulticurveCutData n r)(e:Fin s≃Fin r)(c:Fin D.components)
  (lab:Fin k≃CarrierSide D c)

/-- Complete physical slots, pulled back along the whole actual edge map. -/
def edgeLabelling : Fin k≃CarrierSide (edgePullback D e) c :=
  lab.trans (edgeSideEquiv D e c).symm

theorem edgeLabelling_complete (i:Fin k) :
    halfSideEquiv e (edgeLabelling D e c lab i).val=(lab i).val :=
  congrArg Subtype.val ((edgeSideEquiv D e c).apply_symm_apply (lab i))

theorem edgeLabelling_edge (i:Fin k) :
    e (edgeOf (edgePullback D e) c (edgeLabelling D e c lab) i)=edgeOf D c lab i :=
  congrArg Prod.fst (edgeLabelling_complete D e c lab i)

theorem edgeLabelling_opposite (i:Fin k) :
    oppositeVertex (edgePullback D e) c (edgeLabelling D e c lab) i=oppositeVertex D c lab i := by
  have h1:=congrArg Prod.fst (edgeLabelling_complete D e c lab i)
  have h2:=congrArg Prod.snd (edgeLabelling_complete D e c lab i)
  change e (edgeLabelling D e c lab i).val.1=(lab i).val.1 at h1
  change (edgeLabelling D e c lab i).val.2=(lab i).val.2 at h2
  change D.edgeVertex (e ((edgeLabelling D e c lab i).val.1),
    (edgeLabelling D e c lab i).val.2.rev)=D.edgeVertex ((lab i).val.1,(lab i).val.2.rev)
  rw [h1,h2]

theorem edgeLabelling_self (f:Fin s) :
    f∈selfEdges (edgePullback D e) c ↔e f∈selfEdges D c := by
  rw [mem_selfEdges,mem_selfEdges]

theorem edgeLabelling_pair (f:Fin s) :
    pairFiber (edgePullback D e) c (edgeLabelling D e c lab) f=pairFiber D c lab (e f) := by
  ext i
  rw [mem_pairFiber,mem_pairFiber]
  rw [←edgeLabelling_edge D e c lab i]
  exact e.injective.eq_iff.symm

theorem edgeLabelling_pairs :
    pairs (edgePullback D e) c (edgeLabelling D e c lab)=pairs D c lab := by
  ext a
  constructor
  · rintro ha
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨e f,(edgeLabelling_self D e c f).mp hf,
      (edgeLabelling_pair D e c lab f).symm⟩
  · rintro ha
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨e.symm f,?_,?_⟩
    · apply (edgeLabelling_self D e c (e.symm f)).mpr
      simpa only [e.apply_symm_apply] using hf
    · rw [edgeLabelling_pair,e.apply_symm_apply]

theorem edgeLabelling_outer (v:Fin D.components) :
    outerFiber (edgePullback D e) c (edgeLabelling D e c lab) v=outerFiber D c lab v := by
  ext i
  rw [mem_outerFiber,mem_outerFiber,edgeLabelling_opposite]

theorem edgeLabelling_outside :
    outsideVertices (edgePullback D e) c (edgeLabelling D e c lab)=outsideVertices D c lab := by
  ext v
  rw [mem_outsideVertices,mem_outsideVertices]
  simp only [edgeLabelling_outer]

theorem edgeLabelling_blocks :
    blocks (edgePullback D e) c (edgeLabelling D e c lab)=blocks D c lab := by
  unfold blocks
  rw [edgeLabelling_outside]
  apply Finset.image_congr
  intro v _hv
  exact edgeLabelling_outer D e c lab v

theorem edgeLabelling_exterior (he:∃i:Fin k,oppositeVertex D c lab i≠c) :
    ∃i:Fin k,oppositeVertex (edgePullback D e) c (edgeLabelling D e c lab) i≠c := by
  obtain ⟨i,hi⟩:=he
  exact ⟨i,by rwa [edgeLabelling_opposite]⟩

/-- Whole original pairs/blocks, including EVERY labelled slot. -/
theorem edgeLabelling_pattern (he:∃i:Fin k,oppositeVertex D c lab i≠c) :
    toSlotPattern (edgePullback D e) c (edgeLabelling D e c lab)
      (edgeLabelling_exterior D e c lab he)=toSlotPattern D c lab he := by
  apply slotPattern_ext
  · exact edgeLabelling_pairs D e c lab
  · exact edgeLabelling_blocks D e c lab

end WP.V5.SlotMatching
