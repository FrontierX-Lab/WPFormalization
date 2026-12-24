import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutSeed
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestMarkedEncoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestInteriorReadout

/-! The chart whose incoming slot is the original physical red leaf
retains the original orientation. Both the singleton-root case and the
retained head patch use exactly the original child codes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentOriginal OrdinaryOffspring
open FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

def rootLeafSeed (t : FiniteTree) (z : Triangle) : FiniteForestSeed :=
  let p : PatchShape := ⟨.nil,some (.inl ())⟩
  let i : InteriorIndex p := .inr ()
  ⟨p,⟨WP.V5.BC.emptyCoordinates,⟨i,⟨0,interiorDegree_pos p i⟩,z⟩⟩,fun _ => t⟩

theorem rootLeafSeed_cells (t : FiniteTree) (z : Triangle) (h : StrictAdmissible 0 t.1 t.2)
    (hn : noRightCubicAngles t) (hCut : parentCut t (nodeRootIndex t.1)) :
    BlobPatchCell (rootLeafSeed t z).1 (rootLeafSeed t z).2.1.1 ∧
      ∀ j : BlackPort (rootLeafSeed t z).1,
        StrictAdmissible (Real.pi / 2) ((rootLeafSeed t z).2.2 j).1
          ((rootLeafSeed t z).2.2 j).2 := by
  obtain ⟨h₁,h₂⟩ := rootLeaf_patch_of_cut t h hn hCut
  exact ⟨h₁,fun _ => h₂⟩

theorem rootLeafSeed_fullForestTree (t : FiniteTree) (z : Triangle) :
    fullForestTree (rootLeafSeed t z) = t := by
  let f := rootLeafSeed t z
  have hUp : forestUpTree f = finiteEmptyTree := forestSlotTree_red f (.inl ()) rfl
  have hKid : forestDownTrees f () = t :=
    forestSlotTree_black f (.inr ()) (fun h => by cases h)
  have hDown : forestDownTree f = t := by
    have hFam : forestDownTrees f = fun _ => t := funext fun x => by cases x; exact hKid
    change graftFiniteTree .nil f.2.1.1 (fun j => (forestDownTrees f j).1)
      (fun j => (forestDownTrees f j).2) = t
    rw [hFam]
    rfl
  change swingFiniteTree (forestUpTree f) (forestDownTree f) = t
  rw [hUp,hDown]
  rfl

/-- If the actual marked component is the cut incoming leaf, its original
marked code is recovered literally from this singleton red-slot chart. -/
theorem rootLeafSeed_original_marked (q : MarkedCode)
    (hCut : parentCut (forgetMark q) (nodeRootIndex q.1))
    (hRoot : blobProjection (.inl (forgetMark q)) (finiteMarkedVertex q) =
      blobProjection (.inl (forgetMark q)) (vertexIndexEquiv (forgetMark q) (.inl ()))) :
    fullForestMarkedCode (rootLeafSeed (forgetMark q) q.2.2.2.2) = q := by
  let t := forgetMark q
  let f := rootLeafSeed t q.2.2.2.2
  have hT : forgetMark (fullForestMarkedCode f) = t := rootLeafSeed_fullForestTree t _
  have hV := rootLeaf_component_singleton_of_cut t hCut (finiteMarkedVertex q) hRoot
  have hI : q.2.2.1 = .inr (.inl ()) := by
    apply (indexEquiv t).injective
    change finiteMarkedVertex q =
      vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inr (.inl ())))
    rw [vertexPartition_leaf]
    exact hV
  have hQPort : finiteMarkedPort q = 0 := by
    rcases q with ⟨s,x,i,c,z⟩
    change i = .inr (.inl ()) at hI
    subst i
    apply Fin.ext
    change c.val = 0
    have hc : c.val < 1 := c.isLt
    omega
  refine finiteMarkedCode_eq_of_same_data _ _ hT ?_ ?_ rfl
  · rw [hV,actual_vertexIndex_val]
    exact fullForestMarkedCode_vertexAddress_of_red f rfl
  · rw [fullForestMarkedCode_port,hQPort]
    exact Fin.ext rfl

def retainedRedPatch (t : FiniteTree) : PatchShape :=
  candidatePatch (crop (decode t.1 t.2)) true

def retainedRedSeed (t : FiniteTree) (m : PatchRootMark (retainedRedPatch t)) : FiniteForestSeed :=
  let a := decode t.1 t.2
  ⟨retainedRedPatch t,⟨candidateAngles (crop a) true,m⟩,croppedPatchChildren a t true⟩

theorem retainedRedSeed_cells (t : FiniteTree) (m : PatchRootMark (retainedRedPatch t))
    (h : StrictAdmissible 0 t.1 t.2) (hn : noRightCubicAngles t)
    (hRed : rootHeadIncomingRed (decode t.1 t.2) = true) :
    let f := retainedRedSeed t m
    BlobPatchCell f.1 f.2.1.1 ∧
      ∀ j, StrictAdmissible (Real.pi / 2) (f.2.2 j).1 (f.2.2 j).2 :=
  rootHead_patch_of_retainedRed t h hn hRed

theorem retainedRedSeed_fullForestTree (t : FiniteTree) (m : PatchRootMark (retainedRedPatch t))
    (h : StrictAdmissible 0 t.1 t.2) : fullForestTree (retainedRedSeed t m) = t := by
  let f := retainedRedSeed t m
  let a := decode t.1 t.2
  let c := crop a
  have hUp : forestUpTree f = finiteEmptyTree := forestSlotTree_red f (.inl ()) rfl
  have hKid (j : LeafNodeIndex f.1.shape) : forestDownTrees f j = croppedLeafCell c j :=
    forestSlotTree_black f (.inr j) (fun hh => by cases hh)
  have hFam : forestDownTrees f = fun j => croppedLeafCell c j := funext hKid
  have hDown : forestDownTree f = t := by
    change graftFiniteTree f.1.shape f.2.1.1 (fun j => (forestDownTrees f j).1)
      (fun j => (forestDownTrees f j).2) = _
    rw [hFam]
    have hp := pack_actual_tree_eq_grafted_leaf_cells a (strict_decode_allPositive t.1 0 t.2 h)
    rw [pack_decode] at hp
    exact hp.symm
  change swingFiniteTree (forestUpTree f) (forestDownTree f) = t
  rw [hUp,hDown]
  rfl

/-- The retained incoming-red chart covers the exact original angles
and marked vertex of every code in this head-component case. -/
theorem retainedRedSeed_covers_original_vertex (q : MarkedCode)
    (h : StrictAdmissible 0 q.1 q.2.1) (hn : noRightCubicAngles (forgetMark q))
    (hRed : rootHeadIncomingRed (decode q.1 q.2.1) = true)
    (hRoot : blobProjection (.inl (forgetMark q)) (finiteMarkedVertex q) =
      blobProjection (.inl (forgetMark q)) (vertexIndexEquiv (forgetMark q) (.inl ()))) :
    ∃ m : PatchRootMark (retainedRedPatch (forgetMark q)),
      let f := retainedRedSeed (forgetMark q) m
      fullForestTree f = forgetMark q ∧
        (finiteMarkedVertex (fullForestMarkedCode f)).val = (finiteMarkedVertex q).val ∧
        BlobPatchCell f.1 f.2.1.1 ∧
        ∀ j, StrictAdmissible (Real.pi / 2) (f.2.2 j).1 (f.2.2 j).2 := by
  let t := forgetMark q
  let a := decode t.1 t.2
  let R := castFiniteVertex (pack_decode t.1 t.2)
  let root := vertexIndexEquiv t (.inl ())
  let head := vertexIndexEquiv t (.inr (nodeRootIndex t.1))
  have hRootVal : R (rootVertex (.inl (packAngleTree a))) = root := by
    apply Subtype.ext
    exact castFiniteVertex_val _ _
  have hHeadVal : R (headVertex a) = head := by
    apply Subtype.ext
    change (castFiniteVertex (pack_decode t.1 t.2) (headVertex a)).val = _
    rw [castFiniteVertex_val]
    change some [] = (vertexIndexEquiv t (.inr (nodeRootIndex t.1))).val
    rw [actual_vertexIndex_val]
    change some [] = some (nodeAddress t.1 (nodeRootIndex t.1))
    rw [nodeRoot_address]
  have hPositive : allPositive a := strict_decode_allPositive t.1 0 t.2 h
  have hSame := (castFinite_blobEquality (pack_decode t.1 t.2) _ _).mp
    (root_head_same_blob_of_red a (allPositive_positiveHead a hPositive) hRed)
  change blobProjection (.inl t) (R (rootVertex (.inl (packAngleTree a)))) =
    blobProjection (.inl t) (R (headVertex a)) at hSame
  rw [hRootVal,hHeadVal] at hSame
  obtain ⟨i,hi,_⟩ := rootHead_original_interior_readout t 0 h (finiteMarkedVertex q)
    (hRoot.trans hSame)
  have hAddr : vertexAddress (rootHeadPatch a).shape (interiorEmbedding (rootHeadPatch a) i) =
      (finiteMarkedVertex q).val := by
    have h₀ := originalVertex_val a (interiorGeometricVertex (rootHeadPatch a) (rootHeadAngles a) i)
    change (originalInteriorMap a i).val =
      (vertexIndexEquiv (skeletonCell (crop a)) (interiorEmbedding (rootHeadPatch a) i)).val at h₀
    rw [actual_vertexIndex_val] at h₀
    exact h₀.symm.trans hi
  have hIndex : ∃ j : InteriorIndex (retainedRedPatch t),
      vertexAddress (retainedRedPatch t).shape (interiorEmbedding (retainedRedPatch t) j) =
        (finiteMarkedVertex q).val := by
    have hExist : ∃ j : InteriorIndex (rootHeadPatch a),
        vertexAddress (rootHeadPatch a).shape (interiorEmbedding (rootHeadPatch a) j) =
          (finiteMarkedVertex q).val := ⟨i,hAddr⟩
    change ∃ j : InteriorIndex (candidatePatch (crop a) (rootHeadIncomingRed a)),
      vertexAddress (candidatePatch (crop a) (rootHeadIncomingRed a)).shape
        (interiorEmbedding (candidatePatch (crop a) (rootHeadIncomingRed a)) j) =
        (finiteMarkedVertex q).val at hExist
    have hRed' : rootHeadIncomingRed a = true := hRed
    rw [hRed'] at hExist
    exact hExist
  obtain ⟨j,hj⟩ := hIndex
  let m : PatchRootMark (retainedRedPatch t) := ⟨j,⟨0,interiorDegree_pos _ j⟩,q.2.2.2.2⟩
  let f := retainedRedSeed t m
  exact ⟨m,retainedRedSeed_fullForestTree t m h,
    (fullForestMarkedCode_vertexAddress_of_red f rfl).trans hj,retainedRedSeed_cells t m h hn hRed⟩

end WP.V5.Brownian.BC.FiniteForestCoding
