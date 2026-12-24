import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentIncidence.RetainedCubics
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! A selected retained red leaf maps to an actual ORIGINAL folded-leaf
vertex. A black stub is excluded by redLeafAt and receives no red triangle. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentIncidence
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch

def restoreRedLeaf : (c : CroppedTree) → (i : LeafNodeIndex (skeletonCell c).1) →
    redLeafAt c i → LeafNodeIndex (restoredCell c).1 :=
  CroppedTree.rec (fun i _ => i) (fun _ _ h => False.elim h)
    (fun _ _ _ L R i => match i with
      | Sum.inl j => fun h => Sum.inl (L j h)
      | Sum.inr j => fun h => Sum.inr (R j h))

theorem restoreRedLeaf_node (c : CroppedTree) : ∀ (i : LeafNodeIndex (skeletonCell c).1) (hi : redLeafAt c i),
    restoreNode c (embedLeafNode (skeletonCell c).1 i)=
      embedLeafNode (restoredCell c).1 (restoreRedLeaf c i hi) := by
  induction c with
  | redLeaf => intro i hi; rfl
  | blackLeaf t => intro i hi; exact False.elim hi
  | cubic ab l r hl hr =>
    intro i hi
    cases i with
    | inl i => exact congrArg (fun z => Sum.inr (Sum.inl z)) (hl i hi)
    | inr i => exact congrArg (fun z => Sum.inr (Sum.inr z)) (hr i hi)

theorem restoreGeometricVertex_redLeaf (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : redLeafAt c i) :
    restoreGeometricVertex c (actualLeafVertex (skeletonCell c) (Sum.inr i))=
      actualLeafVertex (restoredCell c) (Sum.inr (restoreRedLeaf c i hi)) := by
  change vertexIndexEquiv (restoredCell c) (restoreVertex c
    ((vertexIndexEquiv (skeletonCell c)).symm
      (vertexIndexEquiv (skeletonCell c) (vertexPartitionEquiv (skeletonCell c).1 (Sum.inr (Sum.inr i))))))= _
  rw [Equiv.symm_apply_apply,vertexPartition_leaf]
  change vertexIndexEquiv (restoredCell c)
    (Sum.inr (restoreNode c (embedLeafNode (skeletonCell c).1 i)))= _
  rw [restoreRedLeaf_node c i hi]
  exact congrArg (vertexIndexEquiv (restoredCell c))
    (vertexPartition_leaf (restoredCell c).1 (Sum.inr (restoreRedLeaf c i hi))).symm

theorem restored_redLeaf_is_actual_leaf (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : redLeafAt c i) :
    IsLeaf (.inl (restoredCell c))
      (restoreGeometricVertex c (actualLeafVertex (skeletonCell c) (Sum.inr i))) := by
  rw [restoreGeometricVertex_redLeaf c i hi]
  exact actual_vertexAngles_leaf (restoredCell c) _

theorem restored_firstRed_is_actual_leaf (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : firstRed c=some i) :
    IsLeaf (.inl (restoredCell c))
      (restoreGeometricVertex c (actualLeafVertex (skeletonCell c) (Sum.inr i))) :=
  restored_redLeaf_is_actual_leaf c i (firstRed_sound c i hi)

theorem restoreGeometricVertex_root (c : CroppedTree) :
    restoreGeometricVertex c (rootVertex _)=rootVertex _ := by
  apply Subtype.ext
  exact restoreGeometricVertex_val c (rootVertex _)

theorem restored_redLeaf_NonobtuseHalf (c : CroppedTree) (i : LeafNodeIndex (skeletonCell c).1)
    (hi : redLeafAt c i) (j : Fin 3) :
    NonobtuseHalf (.inl (restoredCell c))
      (restoreGeometricVertex c (actualLeafVertex (skeletonCell c) (Sum.inr i))) j := by
  unfold NonobtuseHalf
  rw [restored_redLeaf_is_actual_leaf c i hi]
  trivial

end WP.V5.Brownian.BC.ComponentIncidence
