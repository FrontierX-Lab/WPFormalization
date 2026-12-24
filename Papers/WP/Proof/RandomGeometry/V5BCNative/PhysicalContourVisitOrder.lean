import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.FiniteGraft

/-! The normalized contour uses both traversals of every original edge
address, in the plane order from the implicit root leaf. This constructs
the visit schedule before identifying it with the physical red subarcs. -/

noncomputable section
set_option autoImplicit false
open scoped unitInterval
open Set

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FirstCut HeadBlob CyclicReroot

/-- On entering a subtree, move along its incoming edge, explore its
left then right subtree, and return on the same incoming edge. The
direction is true on entry and false on return. -/
def contourEdgeVisits : AngleTree → List (List Bool × Bool)
  | .nil => [([],true),([],false)]
  | .node _ L R =>
      [([],true)] ++ (contourEdgeVisits L).map (fun q => (false :: q.1,q.2)) ++
        (contourEdgeVisits R).map (fun q => (true :: q.1,q.2)) ++ [([],false)]

private theorem contourEdgeVisits_prefix_filter (L : List (List Bool × Bool))
    (b : Bool) (p : List Bool) :
    (L.map (fun q => (b :: q.1,q.2))).filter (fun q => decide (q.1 = p)) =
      match p with
      | [] => []
      | c :: q =>
        if b = c then (L.filter (fun p => decide (p.1 = q))).map (fun p => (b :: p.1,p.2))
          else [] := by
  cases p with
  | nil =>
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
  | cons c p =>
    by_cases hb : b = c
    · subst c
      induction L with
      | nil => simp
      | cons x L ih =>
        by_cases h : x.1 = p <;> simp [h,ih]
    · induction L with
      | nil => simp [hb]
      | cons x L ih => simp [hb,ih]

private theorem treeAfter_node_cons (ab : ℝ × ℝ) (L R : AngleTree)
    (b : Bool) (p : List Bool) :
    treeAfter (.node ab L R) (b :: p) = treeAfter (if b then R else L) p := by
  cases b <;> rfl

/-- The literal tree traversal visits each existing edge exactly twice,
first on entry and then on return. Invalid edges never occur. -/
theorem contourEdgeVisits_filter_address (T : AngleTree) (p : List Bool) :
    (contourEdgeVisits T).filter (fun q => decide (q.1 = p)) =
      if (treeAfter T p).isSome then [(p,true),(p,false)] else [] := by
  induction T generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons b p =>
      have h : (treeAfter (.nil : AngleTree) (b :: p)).isSome = false := by
        simp only [treeAfter,List.foldl_cons,treeChild,Option.bind_some]
        rw [List.foldl_fixed' (fun _ => rfl)]
        rfl
      simp [contourEdgeVisits,h]
  | node ab L R ihL ihR =>
    cases p with
    | nil =>
      simp [contourEdgeVisits,List.filter_append,contourEdgeVisits_prefix_filter,treeAfter]
    | cons b p =>
      cases b
      · rw [treeAfter_node_cons]
        simp only [contourEdgeVisits,List.filter_append,contourEdgeVisits_prefix_filter,
          Bool.true_eq_false,ite_false,ite_true,ihL,List.filter_cons,List.filter_nil,
          List.append_nil]
        by_cases h : (treeAfter L p).isSome = true <;> simp [h]
      · rw [treeAfter_node_cons]
        simp only [contourEdgeVisits,List.filter_append,contourEdgeVisits_prefix_filter,
          Bool.false_eq_true,ite_false,ite_true,ihR,List.filter_cons,List.filter_nil,
          List.append_nil]
        by_cases h : (treeAfter R p).isSome = true <;> simp [h]

theorem contourEdgeVisits_length_add_two (T : AngleTree) :
    (contourEdgeVisits T).length + 2 = 4 * T.numLeaves := by
  induction T with
  | nil => rfl
  | node ab L R ihL ihR =>
    simp only [contourEdgeVisits,List.length_append,List.length_cons,List.length_nil,
      List.length_map,BinaryTree.numLeaves]
    omega

/-- This is the visit list of the original finite angle tree in the
geometric code, including the edge incident to the implicit root leaf. -/
def finiteContourEdgeVisits (t : FiniteTree) : List (List Bool × Bool) :=
  contourEdgeVisits (decode t.1 t.2)

/-- The exact time duration is (4N-2) where (N) counts the nonroot
leaves. With Budd–Curien's (n=N+1) it is their (4n-6). -/
theorem finiteContourEdgeVisits_length (t : FiniteTree) :
    (finiteContourEdgeVisits t).length = 4 * t.1.numLeaves - 2 := by
  have hn : (decode t.1 t.2).numLeaves = t.1.numLeaves := by
    rw [native_decode_legacy,WP.V5.BC.decode_numLeaves]
  rw [finiteContourEdgeVisits,← hn]
  exact Nat.eq_sub_of_add_eq (contourEdgeVisits_length_add_two _)

open Classical in
/-- The visit list is indexed by the same valid addresses used by the
actual surface gluing, with both directions present for each edge. -/
theorem finiteContourEdgeVisits_filter_actual_edge (t : FiniteTree) (p : List Bool) :
    (finiteContourEdgeVisits t).filter (fun q => decide (q.1 = p)) =
      if ValidAddress (.inl t) p then [(p,true),(p,false)] else [] := by
  classical
  let C : Code := .inl t
  have hTrace : ValidAddress C p ↔ (treeAfter (decode t.1 t.2) p).isSome := by
    change (traceFrom C (.finite (decode t.1 t.2),0) p).isSome ↔ _
    rw [traceFrom_finite_isSome]
  rw [finiteContourEdgeVisits,contourEdgeVisits_filter_address]
  by_cases hp : ValidAddress C p
  · simp [C,hp,hTrace.mp hp]
  · have hn : ¬ (treeAfter (decode t.1 t.2) p).isSome := fun h => hp (hTrace.mpr h)
    simp [C,hp,hn]

/-- The actual edge addresses provide the precise input to the pending
red-arc incidence. Each directed occurrence occupies its original
unit time interval before normalization. -/
def finiteContourEdgeFullyVisited (t : FiniteTree) (edge : Edge (.inl t)) (s u : I) : Prop :=
  ∀ i : Fin (finiteContourEdgeVisits t).length, ((finiteContourEdgeVisits t).get i).1 = edge.val →
    (s : ℝ) ≤ i.val / ((finiteContourEdgeVisits t).length : ℝ) ∧
      ((i.val : ℝ) + 1) / ((finiteContourEdgeVisits t).length : ℝ) ≤ u

/-- Neighboring branches meet at actual paired triangle sides. -/
def contourNeighbors (c : Code) (v w : Vertex c) : Prop :=
  ∃ j k, AdjacentSides c v j w k ∨ AdjacentSides c w j v k

/-- A vertex reachable by at most two actual paired sides. -/
def contourVertexWithinTwo (c : Code) (v w : Vertex c) : Prop :=
  v = w ∨ contourNeighbors c v w ∨
    ∃ u, contourNeighbors c v u ∧ contourNeighbors c u w

/-- Distance from a triangle vertex to an edge is the lesser of the
two endpoint distances in the original side-incidence tree. -/
def finiteContourEdgeWithinTwo (t : FiniteTree) (v : Vertex (.inl t)) (edge : Edge (.inl t)) : Prop :=
  ∃ (a b : Vertex (.inl t)) (j k : Fin 3),
    b.val = some edge.val ∧ AdjacentSides (.inl t) a j b k ∧
      (contourVertexWithinTwo (.inl t) v a ∨ contourVertexWithinTwo (.inl t) v b)

end WP.V5.Brownian.BC
