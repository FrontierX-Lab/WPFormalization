import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestRootRedSeed
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPatch

/-! The literal actual crop of an assembled down-half reads back all
original angular patch data and every complete child at a down-side slot. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

private theorem halfType_decode_frontier (t : FiniteTree)
    (h : StrictAdmissible (Real.pi / 2) t.1 t.2) :
    positiveHead (decode t.1 t.2) ∧ incomingNonobtuse (decode t.1 t.2) := by
  refine ⟨allPositive_positiveHead _ (strict_decode_allPositive _ _ _ h),?_⟩
  have hRed := rootHeadIncomingRed_false_of_strictHalf t h
  simpa [rootHeadIncomingRed] using hRed

/-- Every original angular and saved-branch datum in the black incoming
chart is recovered by the actual crop of its assembled lower half. -/
theorem forestDownTree_crop_black (d : FiniteForestSeed) (red : Option (LeafNodeIndex d.1.shape))
    (hRed : d.1.redLeaf = red.map Sum.inr) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    let D := forestDownTree d
    crop (decode D.1 D.2) = fillPatchLeaves d.1.shape d.2.1.1 red
      (fun i => decode (forestDownTrees d i).1 (forestDownTrees d i).2) := by
  have hCell : BlobPatchCell ⟨d.1.shape,red.map Sum.inr⟩ d.2.1.1 := by
    obtain ⟨⟨s,r⟩,⟨x,m⟩,c⟩ := d
    change Option (LeafNodeIndex s) at red
    change r = red.map Sum.inr at hRed
    change BlobPatchCell ⟨s,red.map Sum.inr⟩ x
    rw [← hRed]
    exact h
  change crop (decode (graftLeafShapes d.1.shape (fun i => (forestDownTrees d i).1))
    ((splitGraftedLeaves d.1.shape (fun i => (forestDownTrees d i).1)).symm
      (d.2.1.1,fun i => (forestDownTrees d i).2))) = _
  refine crop_decode_grafted_black_cell _ _ red _ _ ?_ hCell ?_
  · intro i hi
    have hSlot : d.1.redLeaf = some (.inr i) := hRed.trans (congrArg (Option.map Sum.inr) hi)
    change (forestSlotTree d (.inr i)).1 = .nil
    rw [forestSlotTree_red d _ hSlot]
    rfl
  · intro i hi
    have hSlot : d.1.redLeaf ≠ some (.inr i) := by
      rw [hRed]
      intro he
      cases red with
      | none => cases he
      | some r => exact hi (congrArg some (Sum.inr.inj (Option.some.inj he)))
    have hHalf := halfType_decode_frontier _ (hChild ⟨.inr i,hSlot⟩)
    change positiveHead (decode (forestSlotTree d (.inr i)).1 (forestSlotTree d (.inr i)).2) ∧
      incomingNonobtuse (decode (forestSlotTree d (.inr i)).1 (forestSlotTree d (.inr i)).2)
    rw [forestSlotTree_black d _ hSlot]
    exact hHalf

/-- With a retained incoming red leaf and a nontrivial patch, the
actual head crop recovers the angular patch and all the complete children. -/
theorem forestDownTree_crop_red_head (d : FiniteForestSeed) (hr : RootPortRed d.1)
    (hs : d.1.shape ≠ .nil) (h : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2) :
    let D := forestDownTree d
    crop (decode D.1 D.2) = fillPatchLeaves d.1.shape d.2.1.1 none
      (fun i => decode (forestDownTrees d i).1 (forestDownTrees d i).2) := by
  have hCell : BlobPatchCell ⟨d.1.shape,some (.inl ())⟩ d.2.1.1 := by
    obtain ⟨⟨s,r⟩,⟨x,m⟩,c⟩ := d
    change r = some (.inl ()) at hr
    subst r
    exact h
  change crop (decode (graftLeafShapes d.1.shape (fun i => (forestDownTrees d i).1))
    ((splitGraftedLeaves d.1.shape (fun i => (forestDownTrees d i).1)).symm
      (d.2.1.1,fun i => (forestDownTrees d i).2))) = _
  apply crop_decode_grafted_red_head_cell _ _ hs _ _ hCell
  intro i
  have hSlot : d.1.redLeaf ≠ some (.inr i) := by
    change d.1.redLeaf = some (.inl ()) at hr
    rw [hr]
    intro he
    cases he
  have hHalf := halfType_decode_frontier _ (hChild ⟨.inr i,hSlot⟩)
  change positiveHead (decode (forestSlotTree d (.inr i)).1 (forestSlotTree d (.inr i)).2) ∧
    incomingNonobtuse (decode (forestSlotTree d (.inr i)).1 (forestSlotTree d (.inr i)).2)
  rw [forestSlotTree_black d _ hSlot]
  exact hHalf

end WP.V5.Brownian.BC.FiniteForestCoding
