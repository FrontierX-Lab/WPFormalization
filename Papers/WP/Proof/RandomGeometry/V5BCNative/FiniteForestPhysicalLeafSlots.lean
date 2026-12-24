import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchOrbit

/-! An original physical leaf selects exactly one boundary slot of its
marked patch. The cyclic change of patch chart transports that slot
by the original patch's boundary successor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot FiniteAnySidePriorProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

abbrev ForestPhysicalLeaf (d : FiniteForestSeed) :=
  {v : GraftVertex (finiteGraftedData d) // forestLeaf d v}

/-- Read the original boundary slot containing a genuine forest leaf.
Its value is the child's black boundary label or the retained red label. -/
def forestPhysicalLeafSlot (d : FiniteForestSeed) (leaf : ForestPhysicalLeaf d) :
    LeafIndex d.1.shape := by
  rcases leaf with ⟨v,hv⟩
  rcases v with (i |r) | a
  · let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
    change vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inl i))) =
      none at hv
    rw [actual_vertexAngles_cubic] at hv
    cases hv
  · exact redPieceLeaf d.1 r
  · exact a.1.val

theorem forestPhysicalLeafSlot_red (d : FiniteForestSeed) (r : RedPiece d.1)
    (h : forestLeaf d (.inl (.inr r))) :
    forestPhysicalLeafSlot d ⟨.inl (.inr r),h⟩ = redPieceLeaf d.1 r := rfl

theorem forestPhysicalLeafSlot_child (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex ((finiteGraftedData d).children p)) (h : forestLeaf d (.inr ⟨p, v⟩)) :
    forestPhysicalLeafSlot d ⟨.inr ⟨p, v⟩,h⟩ = p.val := rfl

def successorPhysicalLeaf (d : FiniteForestSeed) :
    ForestPhysicalLeaf d ≃ ForestPhysicalLeaf (successorFiniteForest d) :=
  (successorForestVertex d).subtypeEquiv (fun v => (successorForestLeaf d v).symm)

/-- The original patch leaf order is transported along its actual leaf,
whether that slot contains a retained leaf or a complete black child. -/
theorem forestPhysicalLeafSlot_successor (d : FiniteForestSeed) (leaf : ForestPhysicalLeaf d) :
    forestPhysicalLeafSlot (successorFiniteForest d) (successorPhysicalLeaf d leaf) =
      successorLeafEquiv d.1.shape (forestPhysicalLeafSlot d leaf) := by
  rcases leaf with ⟨v,hv⟩
  rcases v with (i | r) | ⟨p, v⟩
  · let t : FiniteTree := ⟨d.1.shape,d.2.1.1⟩
    change vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inl i))) =
      none at hv
    rw [actual_vertexAngles_cubic] at hv
    cases hv
  · have hVertex :
        (successorPhysicalLeaf d ⟨.inl (.inr r),hv⟩).val =
          .inl (successorInteriorIndex d.1 (.inr r)) := successorForestVertex_inl d (.inr r)
    let r' : RedPiece (successorPatch d.1) :=
      Sum.elim (fun _ => exactRedPiece (successorPatch d.1)
        (successorLeafEquiv d.1.shape (redPieceLeaf d.1 r)) (by
          unfold successorPatch
          rw [actualRedPiece_slot]
          rfl)) id (successorInteriorIndex d.1 (.inr r))
    have hr' : successorInteriorIndex d.1 (.inr r) = .inr r' := rfl
    have hNew : (successorPatch d.1).redLeaf = some (redPieceLeaf (successorPatch d.1) r') :=
      actualRedPiece_slot (successorPatch d.1) r'
    have hOld : (successorPatch d.1).redLeaf =
        some (successorLeafEquiv d.1.shape (redPieceLeaf d.1 r)) := by
      unfold successorPatch
      rw [actualRedPiece_slot]
      rfl
    rw [hr'] at hVertex
    let b := successorPhysicalLeaf d ⟨.inl (.inr r),hv⟩
    have hLeaf : b = ⟨.inl (.inr r'),hVertex ▸ b.property⟩ := Subtype.ext hVertex
    change forestPhysicalLeafSlot (successorFiniteForest d) b = _
    rw [hLeaf,forestPhysicalLeafSlot_red,forestPhysicalLeafSlot_red]
    exact Option.some.inj (hNew.symm.trans hOld)
  · let b := successorPhysicalLeaf d ⟨.inr ⟨p, v⟩,hv⟩
    have hVertex : b.val =
        .inr ⟨successorBlackPortEquiv d.1 p,castRealChildVertex (successorChild_code d p) v⟩ :=
      successorForestVertex_inr d p v
    have hLeaf : b =
        ⟨.inr ⟨successorBlackPortEquiv d.1 p,castRealChildVertex (successorChild_code d p) v⟩,
          hVertex ▸ b.property⟩ := Subtype.ext hVertex
    change forestPhysicalLeafSlot (successorFiniteForest d) b = _
    rw [hLeaf,forestPhysicalLeafSlot_child,forestPhysicalLeafSlot_child]
    rfl

private theorem forestPhysicalLeafSlot_tag (d : FiniteForestSeed) (i : LeafIndex d.1.shape)
    (v : NodeIndex (forestSlotTree d i).1)
    (h : forestLeaf d (forestGraftTagVertex d (.inr ⟨i, v⟩))) :
    forestPhysicalLeafSlot d ⟨forestGraftTagVertex d (.inr ⟨i, v⟩),h⟩ = i := by
  by_cases hi : d.1.redLeaf = some i
  · have hEq := forestGraftTagVertex_red d i hi v
    let x : ForestPhysicalLeaf d := ⟨forestGraftTagVertex d (.inr ⟨i, v⟩),h⟩
    have hx : x = ⟨.inl (.inr (exactRedPiece d.1 i hi)),hEq ▸ h⟩ := Subtype.ext hEq
    change forestPhysicalLeafSlot d x = i
    rw [hx,forestPhysicalLeafSlot_red,exactRedPiece_slot]
  · have hEq := forestGraftTagVertex_black d i hi v
    let z := realNodeVertexEquiv (d.2.2 ⟨i,hi⟩)
      (cast (congrArg (fun t : FiniteTree => NodeIndex t.1) (forestSlotTree_black d i hi)) v)
    let x : ForestPhysicalLeaf d := ⟨forestGraftTagVertex d (.inr ⟨i, v⟩),h⟩
    have hx : x = ⟨.inr ⟨⟨i,hi⟩,z⟩,hEq ▸ h⟩ := Subtype.ext hEq
    change forestPhysicalLeafSlot d x = i
    rw [hx,forestPhysicalLeafSlot_child]

def forestPhysicalLeafAtRank (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) : ForestPhysicalLeaf d :=
  let T := fullForestTree d
  let l := (leafOrder T.1).symm k
  let v := actualLeafIndexEquiv T l
  ⟨fullForestVertexEquiv d v.val,(fullForestLeaf d v.val).mp v.property⟩

def forestPhysicalLeafEquiv (d : FiniteForestSeed) :
    Fin ((fullForestTree d).1.numLeaves + 1) ≃ ForestPhysicalLeaf d :=
  ((leafOrder (fullForestTree d).1).symm.trans (actualLeafIndexEquiv (fullForestTree d))).trans
    ((fullForestVertexEquiv d).subtypeEquiv (fullForestLeaf d))

def successorPhysicalLeafRank (d : FiniteForestSeed) :
    Fin ((fullForestTree d).1.numLeaves + 1) ≃
      Fin ((fullForestTree (successorFiniteForest d)).1.numLeaves + 1) :=
  ((forestPhysicalLeafEquiv d).trans (successorPhysicalLeaf d)).trans
    (forestPhysicalLeafEquiv (successorFiniteForest d)).symm

theorem successorPhysicalLeafRank_physical (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    forestPhysicalLeafAtRank (successorFiniteForest d) (successorPhysicalLeafRank d k) =
      successorPhysicalLeaf d (forestPhysicalLeafAtRank d k) :=
  (forestPhysicalLeafEquiv (successorFiniteForest d)).apply_symm_apply _

theorem forestPhysicalLeafRank_slot_successor (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    forestPhysicalLeafSlot (successorFiniteForest d)
      (forestPhysicalLeafAtRank (successorFiniteForest d) (successorPhysicalLeafRank d k)) =
      successorLeafEquiv d.1.shape (forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k)) :=
  (congrArg (forestPhysicalLeafSlot (successorFiniteForest d))
      (successorPhysicalLeafRank_physical d k)).trans
    (forestPhysicalLeafSlot_successor d (forestPhysicalLeafAtRank d k))

/-- The successor in the marked patch's own slot order keeps the same
original rooted angles and the same original marked vertex. -/
theorem successorPhysicalLeafRank_same_root_and_mark (d : FiniteForestSeed)
    (h : BlobPatchCell d.1 d.2.1.1)
    (h' : BlobPatchCell (successorFiniteForest d).1 (successorFiniteForest d).2.1.1)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    let A := fullForestTree d
    let B := fullForestTree (successorFiniteForest d)
    let n := successorPhysicalLeafRank d k
    (⟨afterLeafSuccessors B.1 n.val,afterLeafSuccessorsCoordinates B.1 n.val B.2⟩ : FiniteTree) =
      ⟨afterLeafSuccessors A.1 k.val,afterLeafSuccessorsCoordinates A.1 k.val A.2⟩ ∧
    (finiteMarkedVertex ((FiniteUniformRootMark.cyclicMarkedCode^[n.val])
      (fullForestMarkedCode (successorFiniteForest d)))).val =
      (finiteMarkedVertex ((FiniteUniformRootMark.cyclicMarkedCode^[k.val])
        (fullForestMarkedCode d))).val := by
  let A := fullForestTree d
  let B := fullForestTree (successorFiniteForest d)
  let n := successorPhysicalLeafRank d k
  let a := (leafOrder A.1).symm k
  let b := (leafOrder B.1).symm n
  let va := vertexPartitionEquiv A.1 (.inr a)
  let vb := vertexPartitionEquiv B.1 (.inr b)
  let F := afterLeafSuccessorsVertices A.1 k.val
  let G := afterLeafSuccessorsVertices B.1 n.val
  have hA : F va = .inl () :=
    (afterLeafSuccessorsVertices_at_incoming_iff A.1 k a).mpr ((leafOrder A.1).apply_symm_apply k)
  have hB : G vb = .inl () :=
    (afterLeafSuccessorsVertices_at_incoming_iff B.1 n b).mpr ((leafOrder B.1).apply_symm_apply n)
  have hSame := congrArg Subtype.val (successorPhysicalLeafRank_physical d k)
  have hEq : rotatedForestTreeVertex d va = vb := by
    apply (vertexIndexEquiv B).injective
    apply (fullForestVertexEquiv (successorFiniteForest d)).injective
    exact (rotatedForestTreeVertex_physical d va).trans hSame.symm
  obtain ⟨m,hm,_⟩ := rotatedForestTree_same_root_and_mark d h h' k
  have hmRoot := hm.1
  change afterLeafSuccessorsVertices B.1 m.val (rotatedForestTreeVertex d (F.symm (.inl ()))) =
    .inl () at hmRoot
  rw [← hA,F.symm_apply_apply,hEq] at hmRoot
  have hmn : m = n := ((afterLeafSuccessorsVertices_at_incoming_iff B.1 m b).mp hmRoot).symm.trans
    ((afterLeafSuccessorsVertices_at_incoming_iff B.1 n b).mp hB)
  change m = successorPhysicalLeafRank d k at hmn
  subst m
  exact hm.2

/-- Recover the patch boundary label from the literal original shape
and complete child shapes of the physical leaf. -/
def forestPhysicalLeafSlotFromShape (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) : LeafIndex d.1.shape :=
  let T := fullForestTree d
  let v := vertexPartitionEquiv T.1 (.inr ((leafOrder T.1).symm k))
  let w := (swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1).symm v
  match forestRootTagEquiv d w with
  | .inl _ => .inl ()
  | .inr a => a.1

theorem forestPhysicalLeafSlot_from_shape (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) =
      forestPhysicalLeafSlotFromShape d k := by
  let T := fullForestTree d
  let v := vertexPartitionEquiv T.1 (.inr ((leafOrder T.1).symm k))
  let w := (swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1).symm v
  let y := forestPhysicalLeafAtRank d k
  let V := vertexIndexEquiv T
  have hY : y.val = forestGraftTagVertex d (forestRootTagEquiv d w) := by
    change forestGraftTagVertex d (forestRootTagEquiv d
      ((swingNodeEquiv (forestUpTree d).1 (forestDownTree d).1).symm (V.symm (V v)))) = _
    rw [V.symm_apply_apply]
  change forestPhysicalLeafSlot d y = _
  unfold forestPhysicalLeafSlotFromShape
  change _ = (match forestRootTagEquiv d w with
    | .inl _ => (Sum.inl () : LeafIndex d.1.shape)
    | .inr a => a.1)
  cases hW : forestRootTagEquiv d w with
  | inl j =>
    rw [hW] at hY
    have hVert : y.val = .inl (.inl j) := hY
    have hLeaf : forestLeaf d (.inl (.inl j)) := hVert ▸ y.property
    change vertexAngles (.inl ⟨d.1.shape,d.2.1.1⟩)
      (vertexIndexEquiv ⟨d.1.shape,d.2.1.1⟩
        (vertexPartitionEquiv d.1.shape (.inl j))) = none at hLeaf
    rw [actual_vertexAngles_cubic] at hLeaf
    cases hLeaf
  | inr a =>
    obtain ⟨i,q⟩ := a
    rw [hW] at hY
    have hy : y = ⟨_,hY ▸ y.property⟩ := Subtype.ext hY
    exact (congrArg (forestPhysicalLeafSlot d) hy).trans (forestPhysicalLeafSlot_tag d i q _)

/-- The original incoming patch slot contains exactly the first block
of actual forest leaf ranks, including a possible physical red leaf. -/
theorem forestPhysicalLeafAtRank_slot_incoming_iff (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) :
    forestPhysicalLeafSlot d (forestPhysicalLeafAtRank d k) = .inl () ↔
      k.val < (forestUpTree d).1.numLeaves := by
  let U := forestUpTree d
  let D := forestDownTree d
  let T := fullForestTree d
  let l := (leafOrder T.1).symm k
  let y := forestPhysicalLeafAtRank d k
  let e := swingNodeEquiv U.1 D.1
  have hl : leafOrder T.1 l = k := (leafOrder T.1).apply_symm_apply k
  obtain ⟨i,hi⟩ := (swingBoundaryEquiv U.1 D.1).surjective l
  have hR : k.val = (leafOrder T.1 (swingBoundaryEquiv U.1 D.1 i)).val :=
    congrArg Fin.val (hl.symm.trans (congrArg (leafOrder T.1) hi.symm))
  have hSelected : y.val =
      forestHalfVertexEquiv d
        (Sum.elim (fun a => .inl (embedLeafNode U.1 a))
          (fun a => .inr (embedLeafNode D.1 a)) i) := by
    let a : ForestHalfIndex d :=
      Sum.elim (fun a => .inl (embedLeafNode U.1 a)) (fun a => .inr (embedLeafNode D.1 a)) i
    have hIndex : e a = vertexPartitionEquiv T.1 (.inr l) :=
      (swingNode_leaf U.1 D.1 i).trans (congrArg (fun x => vertexPartitionEquiv T.1 (.inr x)) hi)
    let V := vertexIndexEquiv T
    change forestHalfVertexEquiv d (e.symm (V.symm (V (vertexPartitionEquiv T.1 (.inr l))))) =
      forestHalfVertexEquiv d a
    rw [V.symm_apply_apply,← hIndex,e.symm_apply_apply]
  cases i with
  | inl i =>
    let a := embedLeafNode U.1 i
    have hTag : y.val = forestGraftTagVertex d (.inr ⟨.inl (),a⟩) :=
      hSelected.trans (forestHalfVertexEquiv_slot d (.inl ()) a)
    have hy : y = ⟨_,hTag ▸ y.property⟩ := Subtype.ext hTag
    have hSlot : forestPhysicalLeafSlot d y = .inl () :=
      (congrArg (forestPhysicalLeafSlot d) hy).trans
        (forestPhysicalLeafSlot_tag d (.inl ()) a _)
    have hVal : k.val = (leafNodeOrder U.1 i).val := hR.trans (swingBoundary_rank U.1 D.1 (.inl i))
    exact iff_of_true hSlot (hVal.symm ▸ (leafNodeOrder U.1 i).isLt)
  | inr i =>
    let a := embedLeafNode D.1 i
    let eD := graftNodeIndexEquiv d.1.shape (fun j => (forestDownTrees d j).1)
    have hTag : y.val = forestGraftTagVertex d (forestRootTagEquiv d (.inr a)) := hSelected
    have hRank : k.val = U.1.numLeaves + (leafNodeOrder D.1 i).val :=
      hR.trans (swingBoundary_rank U.1 D.1 (.inr i))
    have hK : ¬ k.val < U.1.numLeaves := by omega
    have hw : a = eD.symm (eD a) := (eD.symm_apply_apply a).symm
    have hTag' := hTag.trans (congrArg (fun x =>
      forestGraftTagVertex d (forestRootTagEquiv d (.inr x))) hw)
    cases hZ : eD a with
    | inl j =>
      have hCorner : y.val = .inl (.inl j) := by
        rw [hZ,forestRootTagEquiv_cubic] at hTag'
        exact hTag'
      have hLeaf : forestLeaf d (.inl (.inl j)) := hCorner ▸ y.property
      change vertexAngles (.inl ⟨d.1.shape,d.2.1.1⟩)
        (vertexIndexEquiv ⟨d.1.shape,d.2.1.1⟩
          (vertexPartitionEquiv d.1.shape (.inl j))) = none at hLeaf
      rw [actual_vertexAngles_cubic] at hLeaf
      cases hLeaf
    | inr j =>
      obtain ⟨j,v⟩ := j
      have hChild : y.val = forestGraftTagVertex d (.inr ⟨.inr j,v⟩) := by
        rw [hZ,forestRootTagEquiv_child] at hTag'
        exact hTag'
      have hy : y = ⟨_,hChild ▸ y.property⟩ := Subtype.ext hChild
      have hSlot : forestPhysicalLeafSlot d y = .inr j :=
        (congrArg (forestPhysicalLeafSlot d) hy).trans
          (forestPhysicalLeafSlot_tag d (.inr j) v _)
      exact iff_of_false (fun h => by cases hSlot.symm.trans h) hK

end WP.V5.Brownian.BC.FiniteForestCoding
