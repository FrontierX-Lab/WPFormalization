import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestComponentAnchor
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutEndpointAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCropHalves
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.BlobNilCells

/-! The canonical incoming edge gives the original root patch and all
complete black-slot trees, including the child facing the old root. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch
open OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

def incomingCutHalves (t : FiniteTree) (i : NodeIndex t.1) : FiniteTree × FiniteTree :=
  let s := nodeCutShapes t.1 .nil i
  let x := nodeCutCoordinates t.1 .nil i (t.2,WP.V5.BC.emptyCoordinates)
  (⟨s.1,x.1⟩,⟨s.2,x.2⟩)

def croppedPatchChildren (t : AngleTree) (up : FiniteTree) (incomingRed : Bool)
    (j : BlackPort (candidatePatch (crop t) incomingRed)) : FiniteTree :=
  match j.val with
  | .inl _ => up
  | .inr k => croppedLeafCell (crop t) k

/-- Strict original cells after reading the chosen patch from an actual
parent cut. The upward child is the full other half, and the crop
reconstructs the exact downward angular coordinates. -/
theorem incomingCutHalves_patch (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (i : NodeIndex t.1) (hi : parentCut t i) :
    let d := (incomingCutHalves t i).1
    let u := (incomingCutHalves t i).2
    let a := decode d.1 d.2
    let c := crop a
    let p := candidatePatch c false
    let children := croppedPatchChildren a u false
    BlobPatchCell p (candidateAngles c false) ∧
      (∀ j, StrictAdmissible (Real.pi / 2) (children j).1 (children j).2) ∧
      d = (⟨graftLeafShapes (skeletonCell c).1 (fun k => (croppedLeafCell c k).1),
        (splitGraftedLeaves (skeletonCell c).1 (fun k => (croppedLeafCell c k).1)).symm
          ((skeletonCell c).2,fun k => (croppedLeafCell c k).2)⟩ : FiniteTree) := by
  let d := (incomingCutHalves t i).1
  let u := (incomingCutHalves t i).2
  let a := decode d.1 d.2
  have ⟨hD,hU⟩ := nodeCutCoordinates_strict_halfType t.1 t.2 hx hn i hi
  have ⟨hNonright,_⟩ := nodeCutCoordinates_noRightCubicAngles t.1 .nil t.2
    WP.V5.BC.emptyCoordinates hn (fun k => Empty.elim k) i
  have hd : packAngleTree a = d := pack_decode d.1 d.2
  have hAP := strict_decode_allPositive d.1 _ d.2 hD
  have hDA : StrictAdmissible (Real.pi / 2) (packAngleTree a).1 (packAngleTree a).2 := by
    rw [hd]
    exact hD
  have hNA : noRightCubicAngles (packAngleTree a) := by
    rw [hd]
    exact hNonright
  refine ⟨ordinaryHalfBlobPatchCell_crop a hDA,?_,hd.symm.trans
    (pack_actual_tree_eq_grafted_leaf_cells a hAP)⟩
  intro j
  rcases j with ⟨j,hj⟩
  cases j with
  | inl j => exact hU
  | inr j => exact strictHalf_croppedLeafCell a (Real.pi / 2) hDA hNA j

/-- If the physical incoming leaf is retained, the exact root patch has
the original incoming red label and the original type-zero coordinates. -/
theorem rootHead_patch_of_retainedRed (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (hRed : rootHeadIncomingRed (decode t.1 t.2) = true) :
    let a := decode t.1 t.2
    let p := candidatePatch (crop a) true
    let children := croppedPatchChildren a t true
    BlobPatchCell p (candidateAngles (crop a) true) ∧
      (∀ j, StrictAdmissible (Real.pi / 2) (children j).1 (children j).2) := by
  let a := decode t.1 t.2
  have hp : RootPortRed (rootHeadPatch a) :=
    (ComponentAdmissible.candidate_RootPortRed _ _).mpr hRed
  have hType : patchIncomingType (rootHeadPatch a) = 0 := ite_eq_left hp
  have ht : packAngleTree a = t := pack_decode t.1 t.2
  have hCell := blobPatchCell_rootHead a (by rw [hType,ht]; exact hx)
  change BlobPatchCell (candidatePatch (crop a) (rootHeadIncomingRed a))
    (candidateAngles (crop a) (rootHeadIncomingRed a)) at hCell
  rw [hRed] at hCell
  refine ⟨hCell,?_⟩
  rintro ⟨j,hj⟩
  cases j with
  | inl j =>
    cases j
    exact (hj rfl).elim
  | inr j =>
    exact strictHalf_croppedLeafCell a 0 (by rwa [ht]) (by rwa [ht]) j

/-- If its original incident seam is cut, the physical incoming leaf is
the genuine singleton red patch with the complete source as its child. -/
theorem rootLeaf_patch_of_cut (t : FiniteTree) (hx : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (hCut : parentCut t (nodeRootIndex t.1)) :
    BlobPatchCell ⟨.nil,some (.inl ())⟩ WP.V5.BC.emptyCoordinates ∧
      StrictAdmissible (Real.pi / 2) t.1 t.2 := by
  refine ⟨trivial_red_blob_cell _ _,?_⟩
  obtain ⟨h,_⟩ := nodeCutCoordinates_strict_halfType t.1 t.2 hx hn (nodeRootIndex t.1) hCut
  rcases t with ⟨s,x⟩
  cases s with
  | nil => exact h
  | node u l r => cases u; exact h

end WP.V5.Brownian.BC.FiniteForestCoding
