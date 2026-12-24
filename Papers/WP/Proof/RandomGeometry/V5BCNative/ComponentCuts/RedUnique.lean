import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.BranchCuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentCuts.RedSelection
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Every retained original red leaf is the selected patch red position,
not merely an arbitrary first representative. This closes the normal at-most-
one-red position adapter needed for the actual interior predicate. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentCuts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible

def physicalNode : (c : CroppedTree) → NodeIndex (skeletonCell c).1 → Prop :=
  CroppedTree.rec (fun _ => True) (fun _ _ => False)
    (fun _ _ _ L R => Sum.elim (fun _ => True) (Sum.elim L R))

theorem physicalNode_cubic (c : CroppedTree) : ∀ i : CubicIndex (skeletonCell c).1,
    physicalNode c (embedCubicNode (skeletonCell c).1 i) := by
  induction c with
  | redLeaf => intro i; exact Empty.elim i
  | blackLeaf t => intro i; exact Empty.elim i
  | cubic ab l r hl hr =>
    intro i
    rcases i with _ | (i | i)
    · trivial
    · exact hl i
    · exact hr i

theorem physicalNode_leaf_iff (c : CroppedTree) : ∀ i : LeafNodeIndex (skeletonCell c).1,
    physicalNode c (embedLeafNode (skeletonCell c).1 i) ↔ redLeafAt c i := by
  induction c with
  | redLeaf => intro i; rfl
  | blackLeaf t => intro i; rfl
  | cubic ab l r hl hr =>
    intro i
    cases i with
    | inl i => exact hl i
    | inr i => exact hr i

theorem physicalNode_crop_root (t : AngleTree) :
    physicalNode (crop t) (nodeRootIndex (skeletonCell (crop t)).1) := by
  cases t <;> trivial

end WP.V5.Brownian.BC.ComponentCuts
