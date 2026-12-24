import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchRotationGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedLeaves
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideCanonicalCover

/-! Changing the marked patch's boundary slot gives the same original
finite folded code when the physical incoming leaf is brought back. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

private def turnSideEquiv (r : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (turnSide r) ((finRotate 3).symm.bijective.iterate r.val)

private theorem turnSideEquiv_add_one (r j : Fin 3) :
    turnSideEquiv r (j + 1) = turnSideEquiv r j + 1 := by
  fin_cases r <;> fin_cases j <;> decide

private theorem perm_symm_add_one (p : Equiv.Perm (Fin 3))
    (h : ∀ j, p (j + 1) = p j + 1) (j : Fin 3) :
    p.symm (j + 1) = p.symm j + 1 := by
  apply p.injective
  rw [h,p.apply_symm_apply,p.apply_symm_apply]

private theorem perm_trans_add_one (p q : Equiv.Perm (Fin 3))
    (hp : ∀ j, p (j + 1) = p j + 1) (hq : ∀ j, q (j + 1) = q j + 1) (j : Fin 3) :
    (p.trans q) (j + 1) = (p.trans q) j + 1 := by
  simp only [Equiv.trans_apply,hp,hq]

private def indexedForestVertex (d : FiniteForestSeed) :
    VertexIndex (fullForestTree d).1 ≃ GraftVertex (finiteGraftedData d) :=
  (vertexIndexEquiv (fullForestTree d)).trans (fullForestVertexEquiv d)

private def indexedForestPort (d : FiniteForestSeed) (v : VertexIndex (fullForestTree d).1) :
    Equiv.Perm (Fin 3) :=
  turnSideEquiv (fullForestRotation d (vertexIndexEquiv (fullForestTree d) v))

def rotatedForestTreeVertex (d : FiniteForestSeed) :
    VertexIndex (fullForestTree d).1 ≃ VertexIndex (fullForestTree (successorFiniteForest d)).1 :=
  ((indexedForestVertex d).trans (successorForestVertex d)).trans
    (indexedForestVertex (successorFiniteForest d)).symm

def rotatedForestTreePort (d : FiniteForestSeed) (v : VertexIndex (fullForestTree d).1) :
    Equiv.Perm (Fin 3) :=
  ((indexedForestPort d v).trans (successorForestPort d (indexedForestVertex d v))).trans
    (indexedForestPort (successorFiniteForest d) (rotatedForestTreeVertex d v)).symm

private theorem rotatedForestTreeVertex_apply (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) :
    indexedForestVertex (successorFiniteForest d) (rotatedForestTreeVertex d v) =
      successorForestVertex d (indexedForestVertex d v) :=
  (indexedForestVertex (successorFiniteForest d)).apply_symm_apply _

/-- The literal rotating forest diagram sends the same actual
physical vertex through the original patch-slot equivalence. -/
theorem rotatedForestTreeVertex_physical (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) :
    fullForestVertexEquiv (successorFiniteForest d)
      (vertexIndexEquiv (fullForestTree (successorFiniteForest d)) (rotatedForestTreeVertex d v)) =
    successorForestVertex d (fullForestVertexEquiv d (vertexIndexEquiv (fullForestTree d) v)) :=
  rotatedForestTreeVertex_apply d v

private theorem rotatedForestTreePort_apply (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) (j : Fin 3) :
    indexedForestPort (successorFiniteForest d) (rotatedForestTreeVertex d v)
        (rotatedForestTreePort d v j) =
      successorForestPort d (indexedForestVertex d v) (indexedForestPort d v j) :=
  (indexedForestPort (successorFiniteForest d) (rotatedForestTreeVertex d v)).apply_symm_apply _

private theorem rotatedForestTreePort_add_one (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) (j : Fin 3) :
    rotatedForestTreePort d v (j + 1) = rotatedForestTreePort d v j + 1 :=
  perm_trans_add_one _ _
    (perm_trans_add_one _ _ (turnSideEquiv_add_one _)
      (successorForestPort_add_one d (indexedForestVertex d v)))
    (perm_symm_add_one _ (turnSideEquiv_add_one _)) j

private theorem fullForest_indexedPair (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (v w : VertexIndex (fullForestTree d).1) (j k : Fin 3) :
    indexedPaired (fullForestTree d).1 v j w k ↔
      forestPaired d (indexedForestVertex d v) (indexedForestPort d v j)
        (indexedForestVertex d w) (indexedForestPort d w k) :=
  (actual_Paired_indexed (fullForestTree d) v j w k).symm.trans (fullForestPairing d h _ _ _ _)

theorem rotatedForestTreePaired (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (h' : BlobPatchCell (successorFiniteForest d).1 (successorFiniteForest d).2.1.1)
    (v w : VertexIndex (fullForestTree d).1) (j k : Fin 3) :
    indexedPaired (fullForestTree (successorFiniteForest d)).1
      (rotatedForestTreeVertex d v) (rotatedForestTreePort d v j)
      (rotatedForestTreeVertex d w) (rotatedForestTreePort d w k) ↔
        indexedPaired (fullForestTree d).1 v j w k := by
  rw [fullForest_indexedPair _ h',rotatedForestTreeVertex_apply,rotatedForestTreeVertex_apply,
    rotatedForestTreePort_apply,rotatedForestTreePort_apply,successorForestPaired]
  exact (fullForest_indexedPair d h v w j k).symm

private theorem fullForest_indexedOpposite_folded (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) (j : Fin 3) :
    forestOpposite d (indexedForestVertex d v) (indexedForestPort d v j) =
      vertexOpposite (fullForestTree d).1 (fullForestTree d).2 v j :=
  fullForest_indexedOpposite d v j

theorem rotatedForestTreeOpposite (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) (j : Fin 3) :
    vertexOpposite (fullForestTree (successorFiniteForest d)).1
      (fullForestTree (successorFiniteForest d)).2
      (rotatedForestTreeVertex d v) (rotatedForestTreePort d v j) =
      vertexOpposite (fullForestTree d).1 (fullForestTree d).2 v j := by
  rw [← fullForest_indexedOpposite_folded (successorFiniteForest d),rotatedForestTreeVertex_apply,
    rotatedForestTreePort_apply,successorForestOpposite,fullForest_indexedOpposite_folded]

private theorem rotatedForestTreeLeaf (d : FiniteForestSeed)
    (v : VertexIndex (fullForestTree d).1) :
    IsLeaf (.inl (fullForestTree (successorFiniteForest d)))
      (vertexIndexEquiv (fullForestTree (successorFiniteForest d)) (rotatedForestTreeVertex d v)) ↔
    IsLeaf (.inl (fullForestTree d)) (vertexIndexEquiv (fullForestTree d) v) := by
  rw [fullForestLeaf,fullForestLeaf]
  change forestLeaf _ (indexedForestVertex _ (rotatedForestTreeVertex d v)) ↔
    forestLeaf d (indexedForestVertex d v)
  rw [rotatedForestTreeVertex_apply,successorForestLeaf]

/-- The actual former physical root can be selected uniquely in the
reassembled rotated forest and then gives its original literal code. -/
theorem rotatedForestTree_original_root (d : FiniteForestSeed) (h : BlobPatchCell d.1 d.2.1.1)
    (h' : BlobPatchCell (successorFiniteForest d).1 (successorFiniteForest d).2.1.1) :
    let B := fullForestTree (successorFiniteForest d)
    ∃! n : Fin (B.1.numLeaves + 1),
      afterLeafSuccessorsVertices B.1 n.val (rotatedForestTreeVertex d (.inl ())) = .inl () ∧
      (⟨afterLeafSuccessors B.1 n.val,afterLeafSuccessorsCoordinates B.1 n.val B.2⟩ : FiniteTree) =
        fullForestTree d := by
  let A := fullForestTree d
  let B := fullForestTree (successorFiniteForest d)
  let E := rotatedForestTreeVertex d
  have hA : IsLeaf (.inl A) (vertexIndexEquiv A (.inl ())) := actual_vertexAngles_leaf A (.inl ())
  have hB := (rotatedForestTreeLeaf d (.inl ())).mpr hA
  obtain ⟨l,hl⟩ := (actualLeafIndexEquiv B).surjective ⟨_,hB⟩
  have hLeaf : E (.inl ()) = vertexPartitionEquiv B.1 (.inr l) := by
    apply (vertexIndexEquiv B).injective
    exact (congrArg Subtype.val hl).symm
  let n := leafOrder B.1 l
  have hRoot : afterLeafSuccessorsVertices B.1 n.val (E (.inl ())) = .inl () := by
    rw [hLeaf]
    exact (afterLeafSuccessorsVertices_at_incoming_iff B.1 n l).mpr rfl
  let C : FiniteTree := ⟨afterLeafSuccessors B.1 n.val,afterLeafSuccessorsCoordinates B.1 n.val B.2⟩
  let I := E.trans (afterLeafSuccessorsVertices B.1 n.val)
  let port (v : VertexIndex A.1) := (rotatedForestTreePort d v).trans
    (afterLeafSuccessorsPorts B.1 n.val (E v))
  have hRot (v : VertexIndex A.1) (j : Fin 3) : port v (j + 1) = port v j + 1 :=
    perm_trans_add_one _ _ (rotatedForestTreePort_add_one d v)
      (afterLeafSuccessorsPorts_add_one B.1 n.val (E v)) j
  have hP (v w : VertexIndex A.1) (j k : Fin 3) (hg : indexedPaired A.1 v j w k) :
      indexedPaired C.1 (I v) (port v j) (I w) (port w k) :=
    (afterLeafSuccessors_indexedPaired B.1 n.val _ _ _ _).mpr
      ((rotatedForestTreePaired d h h' v w j k).mpr hg)
  have hO (v : VertexIndex A.1) (j : Fin 3) :
      vertexOpposite C.1 C.2 (I v) (port v j) = vertexOpposite A.1 A.2 v j :=
    (afterLeafSuccessors_indexedOpposite B.1 B.2 n.val _ _).trans (rotatedForestTreeOpposite d v j)
  refine ⟨n,⟨hRoot,(finiteTree_eq_of_rooted_oriented_diagram A C I port hRoot hRot hP hO).symm⟩,?_⟩
  rintro n' ⟨hRoot',_⟩
  rw [hLeaf] at hRoot'
  exact ((afterLeafSuccessorsVertices_at_incoming_iff B.1 n' l).mp hRoot').symm

private def indexedForestMark (d : FiniteForestSeed) : VertexIndex (fullForestTree d).1 :=
  (vertexIndexEquiv (fullForestTree d)).symm (finiteMarkedVertex (fullForestMarkedCode d))

private theorem indexedForestMark_read (d : FiniteForestSeed) :
    indexedForestVertex d (indexedForestMark d) = .inl d.2.1.2.1 := by
  change fullForestVertexEquiv d
    (vertexIndexEquiv (fullForestTree d)
      ((vertexIndexEquiv (fullForestTree d)).symm (finiteMarkedVertex (fullForestMarkedCode d)))) = _
  rw [Equiv.apply_symm_apply,fullForestMarkedCode_vertex]

private theorem rotatedForestTree_mark (d : FiniteForestSeed) :
    rotatedForestTreeVertex d (indexedForestMark d) =
      indexedForestMark (successorFiniteForest d) := by
  apply (indexedForestVertex (successorFiniteForest d)).injective
  rw [rotatedForestTreeVertex_apply,indexedForestMark_read,indexedForestMark_read,
    successorForestVertex_inl]
  rfl

private theorem forest_mark_reroot_address (d : FiniteForestSeed) (k : ℕ) :
    (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode d))).val =
      vertexAddress (afterLeafSuccessors (fullForestTree d).1 k)
        (afterLeafSuccessorsVertices (fullForestTree d).1 k (indexedForestMark d)) := by
  refine cyclicMarkedCode_iterate_original_address (fullForestMarkedCode d) (fullForestTree d)
    rfl (indexedForestMark d) ?_ k
  rw [← actual_vertexIndex_val]
  change _ = ((vertexIndexEquiv (fullForestTree d))
    ((vertexIndexEquiv (fullForestTree d)).symm (finiteMarkedVertex (fullForestMarkedCode d)))).val
  rw [Equiv.apply_symm_apply]

/-- Arbitrary physical roots carried through a cyclic patch reorientation
give exactly the same original finite angle diagram and marked vertex. -/
theorem rotatedForestTree_same_root_and_mark (d : FiniteForestSeed)
    (h : BlobPatchCell d.1 d.2.1.1)
    (h' : BlobPatchCell (successorFiniteForest d).1 (successorFiniteForest d).2.1.1)
    (m : Fin ((fullForestTree d).1.numLeaves + 1)) :
    let B := fullForestTree (successorFiniteForest d)
    ∃! n : Fin (B.1.numLeaves + 1),
      afterLeafSuccessorsVertices B.1 n.val
        (rotatedForestTreeVertex d ((afterLeafSuccessorsVertices (fullForestTree d).1 m.val).symm
          (.inl ()))) = .inl () ∧
      (⟨afterLeafSuccessors B.1 n.val,afterLeafSuccessorsCoordinates B.1 n.val B.2⟩ : FiniteTree) =
        ⟨afterLeafSuccessors (fullForestTree d).1 m.val,
          afterLeafSuccessorsCoordinates (fullForestTree d).1 m.val (fullForestTree d).2⟩ ∧
      (finiteMarkedVertex ((cyclicMarkedCode^[n.val])
        (fullForestMarkedCode (successorFiniteForest d)))).val =
      (finiteMarkedVertex ((cyclicMarkedCode^[m.val]) (fullForestMarkedCode d))).val := by
  let A := fullForestTree d
  let B := fullForestTree (successorFiniteForest d)
  let E := rotatedForestTreeVertex d
  let F := afterLeafSuccessorsVertices A.1 m.val
  let a : LeafIndex A.1 := (leafOrder A.1).symm m
  let va := vertexPartitionEquiv A.1 (.inr a)
  have hARoot : F va = .inl () :=
    (afterLeafSuccessorsVertices_at_incoming_iff A.1 m a).mpr ((leafOrder A.1).apply_symm_apply m)
  have hA : IsLeaf (.inl A) (vertexIndexEquiv A va) := actual_vertexAngles_leaf A a
  have hB := (rotatedForestTreeLeaf d va).mpr hA
  obtain ⟨b,hb⟩ := (actualLeafIndexEquiv B).surjective ⟨_,hB⟩
  have hBLeaf : E va = vertexPartitionEquiv B.1 (.inr b) := by
    apply (vertexIndexEquiv B).injective
    exact (congrArg Subtype.val hb).symm
  let n := leafOrder B.1 b
  let G := afterLeafSuccessorsVertices B.1 n.val
  have hBRoot : G (E va) = .inl () := by
    rw [hBLeaf]
    exact (afterLeafSuccessorsVertices_at_incoming_iff B.1 n b).mpr rfl
  have hAInv : F.symm (.inl ()) = va := by
    rw [← hARoot,F.symm_apply_apply]
  let T : FiniteTree := ⟨afterLeafSuccessors A.1 m.val,afterLeafSuccessorsCoordinates A.1 m.val A.2⟩
  let S : FiniteTree := ⟨afterLeafSuccessors B.1 n.val,afterLeafSuccessorsCoordinates B.1 n.val B.2⟩
  let J := F.symm.trans (E.trans G)
  let ap (v : VertexIndex A.1) := afterLeafSuccessorsPorts A.1 m.val v
  let bp (w : VertexIndex B.1) := afterLeafSuccessorsPorts B.1 n.val w
  let p (v : VertexIndex T.1) :=
    ((ap (F.symm v)).symm.trans (rotatedForestTreePort d (F.symm v))).trans (bp (E (F.symm v)))
  have hRoot : J (.inl ()) = .inl () := by
    change G (E (F.symm (.inl ()))) = .inl ()
    rw [hAInv,hBRoot]
  have hRot (v : VertexIndex T.1) (j : Fin 3) : p v (j + 1) = p v j + 1 :=
    perm_trans_add_one _ _
      (perm_trans_add_one _ _
        (perm_symm_add_one _ (afterLeafSuccessorsPorts_add_one A.1 m.val (F.symm v)))
        (rotatedForestTreePort_add_one d (F.symm v)))
      (afterLeafSuccessorsPorts_add_one B.1 n.val (E (F.symm v))) j
  have hPair (v w : VertexIndex T.1) (j k : Fin 3) (hv : indexedPaired T.1 v j w k) :
      indexedPaired S.1 (J v) (p v j) (J w) (p w k) := by
    have h0 := (afterLeafSuccessors_indexedPaired A.1 m.val (F.symm v) (F.symm w)
      ((ap (F.symm v)).symm j) ((ap (F.symm w)).symm k)).mp
    have h1 : indexedPaired A.1 (F.symm v) ((ap (F.symm v)).symm j)
      (F.symm w) ((ap (F.symm w)).symm k) := by
      apply h0
      change indexedPaired T.1 (F (F.symm v)) ((ap (F.symm v)) ((ap (F.symm v)).symm j))
        (F (F.symm w)) ((ap (F.symm w)) ((ap (F.symm w)).symm k))
      simpa only [Equiv.apply_symm_apply] using hv
    exact (afterLeafSuccessors_indexedPaired B.1 n.val _ _ _ _).mpr
      ((rotatedForestTreePaired d h h' _ _ _ _).mpr h1)
  have hOpp (v : VertexIndex T.1) (j : Fin 3) :
      vertexOpposite S.1 S.2 (J v) (p v j) = vertexOpposite T.1 T.2 v j := by
    refine (afterLeafSuccessors_indexedOpposite B.1 B.2 n.val _ _).trans
      ((rotatedForestTreeOpposite d _ _).trans ?_)
    have hAngle := (afterLeafSuccessors_indexedOpposite A.1 A.2 m.val
      (F.symm v) ((ap (F.symm v)).symm j)).symm
    change vertexOpposite A.1 A.2 (F.symm v) ((ap (F.symm v)).symm j) =
      vertexOpposite T.1 T.2 (F (F.symm v)) ((ap (F.symm v)) ((ap (F.symm v)).symm j)) at hAngle
    simpa only [Equiv.apply_symm_apply] using hAngle
  have hRawMark : J (F (indexedForestMark d)) =
      G (indexedForestMark (successorFiniteForest d)) := by
    change G (rotatedForestTreeVertex d (F.symm (F (indexedForestMark d)))) = _
    rw [F.symm_apply_apply,rotatedForestTree_mark]
  have hMark := (rooted_oriented_diagram_address_port T.1 S.1 J p hRoot hRot hPair
    (F (indexedForestMark d))).1
  rw [hRawMark] at hMark
  refine ⟨n,⟨hRoot,
    (finiteTree_eq_of_rooted_oriented_diagram T S J p hRoot hRot hPair hOpp).symm,?_⟩,?_⟩
  · rw [forest_mark_reroot_address,forest_mark_reroot_address]
    exact hMark
  · rintro n' ⟨hRoot',_,_⟩
    change afterLeafSuccessorsVertices B.1 n'.val (E (F.symm (.inl ()))) = _ at hRoot'
    rw [hAInv,hBLeaf] at hRoot'
    exact ((afterLeafSuccessorsVertices_at_incoming_iff B.1 n' b).mp hRoot').symm

end WP.V5.Brownian.BC.FiniteForestCoding
