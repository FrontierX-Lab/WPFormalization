import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutSeed
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestInteriorReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideFixedContribution

/-! The actual incoming-cut chart covers the original angles and
marked vertex, including cases in which the old physical root lies in a
complete finite child grafted to the selected patch. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentOriginal
open FiniteForestCoding FiniteUniformRootMark FiniteAnySidePriorProposal
open WP.V5.Brownian.BC.Geometry

private theorem afterLeafSuccessorsMark_index (s : Shape) (k : ℕ) (m : Mark s) :
    (afterLeafSuccessorsMark s k m).1 = afterLeafSuccessorsMarkIndex s k m.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change cyclicMarkIndex (afterLeafSuccessors s k) (afterLeafSuccessorsMark s k m).1 =
      cyclicMarkIndex (afterLeafSuccessors s k) (afterLeafSuccessorsMarkIndex s k m.1)
    rw [ih]

private theorem afterLeafSuccessorsMarkIndex_vertex (s : Shape) (k : ℕ) (i : Index s) :
    vertexPartitionEquiv (afterLeafSuccessors s k) (afterLeafSuccessorsMarkIndex s k i) =
      afterLeafSuccessorsVertices s k (vertexPartitionEquiv s i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let T := afterLeafSuccessors s k
    let j := afterLeafSuccessorsMarkIndex s k i
    change vertexPartitionEquiv (successorShape T) (cyclicMarkIndex T j) =
      successorVertexIndexEquiv T (afterLeafSuccessorsVertices s k (vertexPartitionEquiv s i))
    rw [← ih]
    change vertexPartitionEquiv (successorShape T) (cyclicMarkIndex T j) =
      successorVertexIndexEquiv T (vertexPartitionEquiv T j)
    cases j with
    | inl c => exact (successorVertexIndex_cubic T c).symm
    | inr l => exact (successorVertexIndex_leaf T l).symm

theorem cyclicMarkedCode_iterate_original_address (q : MarkedCode) (t : FiniteTree)
    (hTree : forgetMark q = t) (v : VertexIndex t.1)
    (hMark : (finiteMarkedVertex q).val = vertexAddress t.1 v) (k : ℕ) :
    (finiteMarkedVertex ((cyclicMarkedCode^[k]) q)).val =
      vertexAddress (afterLeafSuccessors t.1 k) (afterLeafSuccessorsVertices t.1 k v) := by
  subst t
  rcases q with ⟨s,x,m⟩
  have hm : vertexPartitionEquiv s m.1 = v := by
    apply (vertexIndexEquiv (⟨s,x⟩ : FiniteTree)).injective
    apply Subtype.ext
    exact hMark.trans (actual_vertexIndex_val ⟨s,x⟩ v).symm
  rw [cyclicMarkedCode_iterate_angles_mark]
  let T : FiniteTree := ⟨afterLeafSuccessors s k,afterLeafSuccessorsCoordinates s k x⟩
  change (vertexIndexEquiv T
    (vertexPartitionEquiv T.1 (afterLeafSuccessorsMark s k m).1)).val = _
  rw [actual_vertexIndex_val,afterLeafSuccessorsMark_index,afterLeafSuccessorsMarkIndex_vertex,hm]
  rfl

private theorem cyclicMarkedCode_iterate_original_angles (q : MarkedCode) (t : FiniteTree)
    (hTree : forgetMark q = t) (k : ℕ) :
    forgetMark ((cyclicMarkedCode^[k]) q) =
      ⟨afterLeafSuccessors t.1 k,afterLeafSuccessorsCoordinates t.1 k t.2⟩ := by
  subst t
  rcases q with ⟨s,x,m⟩
  rw [cyclicMarkedCode_iterate_angles_mark]
  rfl

/-- For a marked component with an actual parent cut, the genuine
incoming-cut chart covers its original angle and selected-vertex value. -/
theorem incomingCutSeed_covers_original_vertex (q : MarkedCode)
    (hx : StrictAdmissible 0 q.1 q.2.1) (hn : noRightCubicAngles (forgetMark q))
    (i : NodeIndex q.1) (hi : parentCut (forgetMark q) i)
    (hv : blobProjection (.inl (forgetMark q)) (finiteMarkedVertex q) =
      blobProjection (.inl (forgetMark q)) (vertexIndexEquiv (forgetMark q) (.inr i))) :
    ∃ m : PatchRootMark (incomingCutPatch (forgetMark q) i),
      let f := incomingCutSeed (forgetMark q) i m
      ∃ k : Fin ((fullForestTree f).1.numLeaves + 1),
        k.val < (forestUpTree f).1.numLeaves ∧
        forgetMark ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode f)) = forgetMark q ∧
        (finiteMarkedVertex ((cyclicMarkedCode^[k.val]) (fullForestMarkedCode f))).val =
          (finiteMarkedVertex q).val ∧
        BlobPatchCell f.1 f.2.1.1 ∧
        ∀ j, StrictAdmissible (Real.pi / 2) (f.2.2 j).1 (f.2.2 j).2 := by
  let t := forgetMark q
  let D := (incomingCutHalves t i).1
  let U := (incomingCutHalves t i).2
  let A := incomingCutAssembly t i
  let a := decode D.1 D.2
  let v := (vertexIndexEquiv t).symm (finiteMarkedVertex q)
  obtain ⟨hD,_⟩ := nodeCutCoordinates_strict_halfType t.1 t.2 hx hn i hi
  have hRed : rootHeadIncomingRed a = false := rootHeadIncomingRed_false_of_strictHalf D hD
  obtain ⟨b,⟨j,hJ,hMarker⟩,_⟩ := incomingCut_original_interior_readout t hx hn i hi _ hv
  have hAddr : vertexAddress (rootHeadPatch a).shape (interiorEmbedding (rootHeadPatch a) b) =
      some (nodeAddress D.1 j) := by
    have h₀ := originalVertex_val a
      (interiorGeometricVertex (rootHeadPatch a) (rootHeadAngles a) b)
    change (originalInteriorMap a b).val =
      (vertexIndexEquiv (skeletonCell (crop a)) (interiorEmbedding (rootHeadPatch a) b)).val at h₀
    rw [actual_vertexIndex_val] at h₀
    rw [actual_vertexIndex_val] at hMarker
    exact h₀.symm.trans hMarker
  have hPhys : ∃ b : InteriorIndex (incomingCutPatch t i),
      vertexAddress (incomingCutPatch t i).shape (interiorEmbedding (incomingCutPatch t i) b) =
        some (nodeAddress D.1 j) := by
    have hOld : ∃ b : InteriorIndex (rootHeadPatch a),
        vertexAddress (rootHeadPatch a).shape (interiorEmbedding (rootHeadPatch a) b) =
          some (nodeAddress D.1 j) := ⟨b,hAddr⟩
    change ∃ b : InteriorIndex (candidatePatch (crop a) (rootHeadIncomingRed a)),
      vertexAddress (candidatePatch (crop a) (rootHeadIncomingRed a)).shape
        (interiorEmbedding (candidatePatch (crop a) (rootHeadIncomingRed a)) b) =
        some (nodeAddress D.1 j) at hOld
    rw [hRed] at hOld
    exact hOld
  obtain ⟨b,hb⟩ := hPhys
  let m : PatchRootMark (incomingCutPatch t i) := ⟨b,⟨0,interiorDegree_pos _ b⟩,q.2.2.2.2⟩
  let f := incomingCutSeed t i m
  have hU := incomingCutSeed_forestUpTree t i m
  have hDown := incomingCutSeed_forestDownTree t hx hn i hi m
  have hA : fullForestTree f = A := by
    change swingFiniteTree (forestUpTree f) (forestDownTree f) = _
    rw [hU,hDown]
    rfl
  have hAddrQ : vertexAddress t.1 v = (finiteMarkedVertex q).val := by
    rw [← actual_vertexIndex_val]
    exact congrArg Subtype.val ((vertexIndexEquiv t).apply_symm_apply (finiteMarkedVertex q))
  have hOldMark : (finiteMarkedVertex (fullForestMarkedCode f)).val =
      vertexAddress A.1 (incomingCutAssemblyVertices t i v) := by
    have hh := fullForestMarkedCode_vertexAddress_of_down f D U hDown hU j hb
    change incomingCutVertexEquiv t i v = .inl j at hJ
    change _ = vertexAddress (swingLeft U.1 D.1)
      (swingNodeEquiv U.1 D.1 ((Equiv.sumComm _ _) (incomingCutVertexEquiv t i v)))
    rw [hJ]
    exact hh
  refine ⟨m,?_⟩
  change ∃ k : Fin ((fullForestTree f).1.numLeaves + 1), _ ∧ _ ∧ _ ∧ _
  have hRootChart := incomingCutAssembly_original_root t i
  obtain ⟨k,⟨hSelect,hBound,hTree⟩,_⟩ := hRootChart
  let k' : Fin ((fullForestTree f).1.numLeaves + 1) := Fin.cast
    (congrArg (fun x : FiniteTree => x.1.numLeaves + 1) hA.symm) k
  have hk : k'.val = k.val := rfl
  refine ⟨k',?_,?_,?_,incomingCutSeed_cells t hx hn i hi m⟩
  · rwa [hk,hU]
  · rw [hk,cyclicMarkedCode_iterate_original_angles (fullForestMarkedCode f) A hA]
    exact hTree
  · rw [hk,cyclicMarkedCode_iterate_original_address (fullForestMarkedCode f) A hA _ hOldMark]
    exact (incomingCutAssembly_reroot_address t i k.val hSelect v).trans hAddrQ

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
