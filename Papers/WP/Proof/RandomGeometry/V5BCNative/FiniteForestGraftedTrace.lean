import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedIndices
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftPatch

/-! The literal angle-tree trace preserves the patch labels and enters
an inserted child with exactly the original leaf's label. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot OrdinaryOffspring HeadBlob ComponentPruning
open WP.V5.Brownian.BC.Geometry

/-- Fill all original slots with whole children, using a trivial child
when the slot is a retained red leaf. -/
def filledAngleTree : (s : Shape) → Coordinates s → (LeafNodeIndex s → AngleTree) → AngleTree
  | .nil,_,children => children ()
  | .node () l r,x,children => .node (firstAngles l r x)
      (filledAngleTree l (leftCoordinates l r x) (fun i => children (.inl i)))
      (filledAngleTree r (rightCoordinates l r x) (fun i => children (.inr i)))

private theorem filledAngleTree_eq_restore_fill (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → AngleTree) :
    filledAngleTree s x children = restore (fillPatchLeaves s x none children) := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    change BinaryTree.node (firstAngles l r x)
      (filledAngleTree l (leftCoordinates l r x) (fun i => children (.inl i)))
      (filledAngleTree r (rightCoordinates l r x) (fun i => children (.inr i))) =
        BinaryTree.node (firstAngles l r x) _ _
    rw [hl,hr]
    rfl

/-- The exact grafted coordinate equivalence constructs this original
angle tree rather than a numerically normalized replacement. -/
theorem decode_splitGraftedLeaves_symm (s : Shape) (x : Coordinates s)
    (t : LeafNodeIndex s → Shape) (y : ∀ i, Coordinates (t i)) :
    decode (graftLeafShapes s t) ((splitGraftedLeaves s t).symm (x,y)) =
      filledAngleTree s x (fun i => decode (t i) (y i)) := by
  rw [filledAngleTree_eq_restore_fill]
  exact (restore_fillPatchLeaves_eq_decode s x none t y (by simp)).symm

private theorem traceFrom_node_left (c : Code) (ab : ℝ × ℝ) (l r : AngleTree)
    (L : ℝ) (p : List Bool) :
    traceFrom c (.finite (.node ab l r),L) (false::p) =
      traceFrom c (.finite l,L+leftLabelIncrement ab.1 ab.2) p := rfl

private theorem traceFrom_node_right (c : Code) (ab : ℝ × ℝ) (l r : AngleTree)
    (L : ℝ) (p : List Bool) :
    traceFrom c (.finite (.node ab l r),L) (true::p) =
      traceFrom c (.finite r,L+rightLabelIncrement ab.1 ab.2) p := rfl

/-- The state at an original grafting slot has the inserted branch and
retains exactly its original incoming label. -/
theorem traceFrom_filledAngleTree_leaf (c : Code) (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → AngleTree) (i : LeafNodeIndex s) (L : ℝ) :
    let a := nodeAddress s (embedLeafNode s i)
    traceFrom c (.finite (filledAngleTree s x children),L) a =
      (traceFrom c (.finite (decode s x),L) a).map (fun z => (.finite (children i),z.2)) := by
  induction s generalizing L with
  | nil => cases i; rfl
  | node u l r hl hr =>
    cases u
    cases i with
    | inl i =>
      change traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (false::_)=
        (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (false::_)).map _
      rw [traceFrom_node_left,traceFrom_node_left]
      exact hl _ _ i _
    | inr i =>
      change traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (true::_)=
        (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (true::_)).map _
      rw [traceFrom_node_right,traceFrom_node_right]
      exact hr _ _ i _

/-- At every retained cubic vertex, the original angles and label are
identical after grafting arbitrary children. -/
theorem traceFrom_filledAngleTree_cubic (c : Code) (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → AngleTree) (i : CubicIndex s) (L : ℝ) :
    let a := nodeAddress s (embedCubicNode s i)
    (traceFrom c (.finite (filledAngleTree s x children),L) a).map
        (fun z => (nodeAngles c z.1,z.2)) =
      (traceFrom c (.finite (decode s x),L) a).map (fun z => (nodeAngles c z.1,z.2)) := by
  induction s generalizing L with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    rcases i with i | (i | i)
    · rfl
    · change (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (false::_)).map _ =
        (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (false::_)).map _
      rw [traceFrom_node_left,traceFrom_node_left]
      exact hl _ _ i _
    · change (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (true::_)).map _ =
        (traceFrom c (.finite (.node (firstAngles l r x) _ _),L) (true::_)).map _
      rw [traceFrom_node_right,traceFrom_node_right]
      exact hr _ _ i _

end WP.V5.Brownian.BC.FiniteForestCoding
