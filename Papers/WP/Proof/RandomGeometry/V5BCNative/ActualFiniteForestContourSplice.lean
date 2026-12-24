import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedChildContourSplice
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingDiagram
import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.PortEvents
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCriticalBranch

/-! The full original finite graft reads each inserted lower child at
its actual part address, after reversing the upper incoming path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot FiniteAnySidePriorProposal VertexRoot StarFactor SelectedChildJoint
open ActualParentTree
open OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry

private theorem treeAfter_append_actual (T : AngleTree) (p q : List Bool) :
    treeAfter T (p ++ q) = (treeAfter T p).bind fun U => treeAfter U q := by
  unfold treeAfter
  rw [List.foldl_append]
  cases h : p.foldl (fun state b => state.bind (treeChild b)) (some T)
  · simp only [Option.bind_none]
    exact List.foldl_fixed' (a := (none : Option AngleTree)) (fun _ => rfl) q
  · rfl

private theorem filledAngleTree_leaf_subtree (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → AngleTree) (i : LeafNodeIndex s) :
    treeAfter (filledAngleTree s x children) (nodeAddress s (embedLeafNode s i)) =
      some (children i) := by
  induction s with
  | nil => cases i; rfl
  | node a l r hl hr =>
    cases a
    cases i with
    | inl i => exact hl (leftCoordinates l r x) (fun j => children (.inl j)) i
    | inr i => exact hr (rightCoordinates l r x) (fun j => children (.inr j)) i

/-- Swinging across the physical upper part inserts the exact second tree
at a right path whose length is the old upper part's true leftmost depth. -/
theorem actual_swing_contour_part_address (s a : Shape) (x : Coordinates s) (y : Coordinates a) :
    treeAfter (decode (swingLeft s a) (swingCoordinates s a (x,y)))
      (List.replicate (extremeBranchOfShape false s) true) = some (decode a y) := by
  induction s generalizing a with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    let z := (WP.V5.BC.splitBranch r a).symm
      (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)
    have h := hl (.node () r a) (leftCoordinates l r x) z
    have hLen : extremeBranchOfShape false (.node () l r) =
        extremeBranchOfShape false l + 1 := by simp
    have hSteps : List.replicate (extremeBranchOfShape false l + 1) true =
        List.replicate (extremeBranchOfShape false l) true ++ [true] := by
      rw [List.replicate_add]
      rfl
    change treeAfter (decode (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y))))
      (List.replicate (extremeBranchOfShape false (.node () l r)) true) = _
    rw [turnBranch_apply,hLen,hSteps,treeAfter_append_actual]
    rw [h]
    change some (decode a (rightCoordinates r a z)) = some (decode a y)
    rw [show rightCoordinates r a z = y from packed_right r a _ _ _]

/-- The actual lower half contains each black child at its original
patch leaf address, with its full stored angle tree. -/
theorem actual_forest_down_child_part_address (d : FiniteForestSeed)
    (i : LeafNodeIndex d.1.shape) (hi : d.1.redLeaf ≠ some (.inr i)) :
    let child := d.2.2 ⟨.inr i,hi⟩
    treeAfter (decode (forestDownTree d).1 (forestDownTree d).2)
      (nodeAddress d.1.shape (embedLeafNode d.1.shape i)) = some (decode child.1 child.2) := by
  intro child
  change treeAfter (decode (graftLeafShapes d.1.shape (fun j => (forestDownTrees d j).1))
    ((splitGraftedLeaves d.1.shape (fun j => (forestDownTrees d j).1)).symm
      (d.2.1.1,fun j => (forestDownTrees d j).2))) _ = _
  rw [decode_splitGraftedLeaves_symm,filledAngleTree_leaf_subtree]
  have hChild : forestDownTrees d i = child := forestSlotTree_black d (.inr i) hi
  change some (decode (forestDownTrees d i).1 (forestDownTrees d i).2) = _
  rw [hChild]


/-- A lower native child is the exact original finite subtree at the
swung upper path followed by its actual retained patch leaf address. -/
theorem actual_finite_forest_lower_child_part_address (d : FiniteForestSeed)
    (i : LeafNodeIndex d.1.shape) (hi : d.1.redLeaf ≠ some (.inr i)) :
    let child := d.2.2 ⟨.inr i,hi⟩
    let p := List.replicate (extremeBranchOfShape false (forestUpTree d).1) true ++
      nodeAddress d.1.shape (embedLeafNode d.1.shape i)
    treeAfter (decode (fullForestTree d).1 (fullForestTree d).2) p =
      some (decode child.1 child.2) := by
  intro child p
  have hDown := actual_swing_contour_part_address (forestUpTree d).1 (forestDownTree d).1
    (forestUpTree d).2 (forestDownTree d).2
  change treeAfter (decode (fullForestTree d).1 (fullForestTree d).2)
    (List.replicate (extremeBranchOfShape false (forestUpTree d).1) true) = _ at hDown
  change treeAfter _ (List.replicate _ true ++ nodeAddress _ (embedLeafNode _ i)) = _
  rw [treeAfter_append_actual,hDown]
  change treeAfter (decode (forestDownTree d).1 (forestDownTree d).2)
    (nodeAddress d.1.shape (embedLeafNode d.1.shape i)) = _
  exact actual_forest_down_child_part_address d i hi

/-- At every original physical root in the upper child, the actual lower
cut followed by the retained patch leaf identifies that same child. -/
theorem actual_rerooted_finite_forest_lower_child_part_address (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2)
    (i : LeafNodeIndex d.1.shape) (hi : d.1.redLeaf ≠ some (.inr i)) :
    let T := forestRerootTree d k.val
    let child := d.2.2 ⟨.inr i,hi⟩
    ∃ v : NodeIndex T.1, parentCut T v ∧
      treeAfter (decode T.1 T.2) (nodeAddress T.1 v ++
        nodeAddress d.1.shape (embedLeafNode d.1.shape i)) = some (decode child.1 child.2) := by
  intro T child
  obtain ⟨v,hv,hDown,_⟩ := forestReroot_incoming_black_cut d k hK hBlack hCells hChildren hStrict
  have hCut := nodeCutCoordinates_decode_lower T.1 .nil v (T.2,WP.V5.BC.emptyCoordinates)
  change treeAfter (decode T.1 T.2) (nodeAddress T.1 v) =
    some (decode (incomingCutHalves T v).1.1 (incomingCutHalves T v).1.2) at hCut
  rw [←hDown] at hCut
  refine ⟨v,hv,?_⟩
  rw [treeAfter_append_actual,hCut]
  exact actual_forest_down_child_part_address d i hi

end WP.V5.Brownian.BC.FiniteForestCoding
