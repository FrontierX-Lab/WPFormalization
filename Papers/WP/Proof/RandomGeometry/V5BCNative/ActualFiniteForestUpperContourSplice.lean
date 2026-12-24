import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestContourSplice

/-! The physical root may lie in the retained upper child. Then the
original swing roots that child at its first physical leaf and inserts the
remaining forest in place of the child's last contour leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot HeadBlob BoundaryPayload
open WP.V5.Brownian.BC.Geometry

/-- Replace precisely the rightmost folded leaf, retaining every other
angle, left child, and cyclic order of the same tree. -/
def insertAtRightContourLeaf : AngleTree → AngleTree → AngleTree
  | .nil,U => U
  | .node ab l r,U => .node ab l (insertAtRightContourLeaf r U)

private theorem swing_preserves_rightContourInsertion (s a b : Shape)
    (x : Coordinates s) (y : Coordinates a) (z : Coordinates b) (U : AngleTree)
    (h : decode a y = insertAtRightContourLeaf (decode b z) U) :
    decode (swingLeft s a) (swingCoordinates s a (x,y)) =
      insertAtRightContourLeaf (decode (swingLeft s b) (swingCoordinates s b (x,z))) U := by
  induction s generalizing a b with
  | nil => exact h
  | node v l r hl hr =>
    cases v
    let y' := (WP.V5.BC.splitBranch r a).symm
      (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)
    let z' := (WP.V5.BC.splitBranch r b).symm
      (rotateAngles (firstAngles l r x),rightCoordinates l r x,z)
    change decode (swingLeft l (.node () r a))
      (swingCoordinates l (.node () r a) (turnBranch l r a (x,y))) =
      insertAtRightContourLeaf (decode (swingLeft l (.node () r b))
        (swingCoordinates l (.node () r b) (turnBranch l r b (x,z)))) U
    rw [turnBranch_apply,turnBranch_apply]
    apply hl (.node () r a) (.node () r b) _ y' z'
    change BinaryTree.node (firstAngles r a y') (decode r (leftCoordinates r a y'))
        (decode a (rightCoordinates r a y')) =
      BinaryTree.node (firstAngles r b z') (decode r (leftCoordinates r b z'))
        (insertAtRightContourLeaf (decode b (rightCoordinates r b z')) U)
    dsimp only [y',z']
    rw [packed_first,packed_first,packed_left,packed_left,packed_right,packed_right,h]

/-- The original finite upper and lower parts are spliced in the true
physical orientation. The upper child is only swung to its next root. -/
theorem actual_finite_forest_upper_child_splices_at_rightmost_leaf (d : FiniteForestSeed) :
    let U := forestUpTree d
    let D := forestDownTree d
    let S := swingFiniteTree U finiteEmptyTree
    decode (fullForestTree d).1 (fullForestTree d).2 =
      insertAtRightContourLeaf (decode S.1 S.2) (decode D.1 D.2) := by
  intro U D S
  exact swing_preserves_rightContourInsertion U.1 D.1 finiteEmptyTree.1 U.2 D.2
    finiteEmptyTree.2 (decode D.1 D.2) rfl

/-- Replacing the rightmost leaf replaces exactly its two directed visits,
with no movement or relabeling of any other original contour visit. -/
theorem contourEdgeVisits_insertAtRightContourLeaf (T U : AngleTree) :
    ∃ (p : List Bool) (before after : List (List Bool × Bool)),
      treeAfter T p = some .nil ∧
      contourEdgeVisits T = before ++ [(p,true),(p,false)] ++ after ∧
      contourEdgeVisits (insertAtRightContourLeaf T U) =
        before ++ (contourEdgeVisits U).map (fun q => (p ++ q.1,q.2)) ++ after := by
  induction T with
  | nil =>
    exact ⟨[],[],[],rfl,rfl,by simp [insertAtRightContourLeaf]⟩
  | node ab l r hl hr =>
    obtain ⟨p,before,after,hP,hT,hU⟩ := hr
    let pref (q : List Bool × Bool) := (true :: q.1,q.2)
    let left := (contourEdgeVisits l).map (fun q => (false :: q.1,q.2))
    refine ⟨true :: p,[([],true)] ++ left ++ before.map pref,
      after.map pref ++ [([],false)],hP,?_,?_⟩
    · simp only [left,pref,contourEdgeVisits,hT,List.map_append,List.map_cons,
        List.append_assoc,List.cons_append,List.nil_append]
    · simp only [insertAtRightContourLeaf,left,pref,contourEdgeVisits,hU,List.map_append,
        List.map_map,List.append_assoc,List.cons_append,List.nil_append]
      rfl

private theorem trace_labels_insertAtRightContourLeaf (c : Code) (T U : AngleTree)
    (L : ℝ) (p : List Bool) (hp : (treeAfter T p).isSome) :
    (traceFrom c (.finite (insertAtRightContourLeaf T U),L) p).map Prod.snd =
      (traceFrom c (.finite T,L) p).map Prod.snd := by
  induction p generalizing T L with
  | nil => rfl
  | cons b p ih =>
    cases T with
    | nil =>
      simp only [treeAfter,List.foldl_cons,treeChild,Option.bind_some] at hp
      rw [List.foldl_fixed' (a := (none : Option AngleTree)) (fun _ => rfl)] at hp
      cases hp
    | node ab l r =>
      cases b
      · rfl
      · have hp' : (treeAfter r p).isSome := hp
        change (traceFrom c (.finite (insertAtRightContourLeaf r U),
          L + rightLabelIncrement ab.1 ab.2) p).map Prod.snd =
            (traceFrom c (.finite r,L + rightLabelIncrement ab.1 ab.2) p).map Prod.snd
        exact ih r (L + rightLabelIncrement ab.1 ab.2) hp'

/-- All physical labels of the upper child are the same after the swing
and graft, including the attaching label on the original rightmost leaf. -/
theorem actual_finite_forest_upper_child_contour_labels (d : FiniteForestSeed) (p : List Bool) :
    let S := swingFiniteTree (forestUpTree d) finiteEmptyTree
    (treeAfter (decode S.1 S.2) p).isSome →
      (trace (.inl (fullForestTree d)) p).map Prod.snd = (trace (.inl S) p).map Prod.snd := by
  intro S hp
  change (traceFrom (.inl (fullForestTree d))
    (.finite (decode (fullForestTree d).1 (fullForestTree d).2),0) p).map Prod.snd =
    (traceFrom (.inl S) (.finite (decode S.1 S.2),0) p).map Prod.snd
  rw [actual_finite_forest_upper_child_splices_at_rightmost_leaf d]
  change (traceFrom (.inl (fullForestTree d))
    (.finite (insertAtRightContourLeaf (decode S.1 S.2)
      (decode (forestDownTree d).1 (forestDownTree d).2)),0) p).map Prod.snd = _
  rw [traceFrom_finite_sameCode (.inl S) (.inl (fullForestTree d)) (decode S.1 S.2) 0 p]
  exact trace_labels_insertAtRightContourLeaf _ _ _ 0 p hp

end WP.V5.Brownian.BC.FiniteForestCoding
