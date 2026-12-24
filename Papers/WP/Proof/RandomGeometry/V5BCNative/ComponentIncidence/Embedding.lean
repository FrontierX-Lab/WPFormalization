import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPatch.RootHead
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Fixed embedding of a pruned skeleton into its SAME fully restored tree.
A black frontier maps to the original removed descendant's root, not to a
new physical folded triangle. Only patch interior vertices are physical. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentIncidence
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch

def restoredCell (c : CroppedTree) : FiniteTree := packAngleTree (restore c)

def restoreNode : (c : CroppedTree) → NodeIndex (skeletonCell c).1 → NodeIndex (restoredCell c).1 :=
  CroppedTree.rec id (fun t _ => nodeRootIndex (packAngleTree t).1)
    (fun _ _ _ L R => Sum.elim Sum.inl
      (Sum.elim (fun i => Sum.inr (Sum.inl (L i))) (fun i => Sum.inr (Sum.inr (R i)))))

def restoreVertex (c : CroppedTree) : VertexIndex (skeletonCell c).1 → VertexIndex (restoredCell c).1 :=
  Sum.map id (restoreNode c)

theorem restoreNode_address (c : CroppedTree) : ∀ i,
    nodeAddress (restoredCell c).1 (restoreNode c i)=nodeAddress (skeletonCell c).1 i := by
  induction c with
  | redLeaf => intro i; rfl
  | blackLeaf t => intro i; exact nodeRoot_address _
  | cubic ab l r hl hr =>
    intro i
    rcases i with _ | (i | i)
    · rfl
    · exact congrArg (List.cons false) (hl i)
    · exact congrArg (List.cons true) (hr i)

theorem restoreNode_injective (c : CroppedTree) : Function.Injective (restoreNode c) := by
  intro i j h
  apply nodeAddress_injective (skeletonCell c).1
  exact (restoreNode_address c i).symm.trans
    ((congrArg (nodeAddress (restoredCell c).1) h).trans (restoreNode_address c j))

theorem restoreVertex_injective (c : CroppedTree) : Function.Injective (restoreVertex c) := by
  intro i j h
  cases i with
  | inl i => cases j <;> cases h <;> rfl
  | inr i =>
    cases j with
    | inl j => cases h
    | inr j => exact congrArg Sum.inr (restoreNode_injective c (Sum.inr.inj h))

theorem restoreVertex_address (c : CroppedTree) (v : VertexIndex (skeletonCell c).1) :
    vertexAddress (restoredCell c).1 (restoreVertex c v)=vertexAddress (skeletonCell c).1 v := by
  cases v with
  | inl v => rfl
  | inr v => exact congrArg some (restoreNode_address c v)

theorem restored_crop_cell (t : AngleTree) : restoredCell (crop t)=packAngleTree t := by
  change packAngleTree (restore (crop t))= _
  rw [restore_crop]

theorem restored_cropFiniteTree_cell (t : FiniteTree) : restoredCell (cropFiniteTree t)=t :=
  restore_cropFiniteTree t

end WP.V5.Brownian.BC.ComponentIncidence
