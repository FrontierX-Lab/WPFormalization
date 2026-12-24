import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalExitClock

/-! The original retained patch is the binary contour with each whole
black-child visit folded to its two genuine boundary traversals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry

/-- A single original patch visit or all visits through one true child. -/
inductive OrdinaryGraftContourSegment where
  | patch (visit : List Bool × Bool)
  | child (address : List Bool) (tree : AngleTree)

namespace OrdinaryGraftContourSegment

def prependDirection (b : Bool) : OrdinaryGraftContourSegment → OrdinaryGraftContourSegment
  | .patch (p, d) => .patch (b :: p, d)
  | .child p U => .child (b :: p) U

/-- Physical visits represented by a segment of the actual DFS. -/
def visits : OrdinaryGraftContourSegment → List (List Bool × Bool)
  | .patch q => [q]
  | .child p U => (contourEdgeVisits U).map (fun q : List Bool × Bool => (p ++ q.1, q.2))

/-- The directed contour visits preserved at the patch boundary. -/
def patchVisits : OrdinaryGraftContourSegment → List (List Bool × Bool)
  | .patch q => [q]
  | .child p _ => [(p, true), (p, false)]

private theorem visits_prefix (b : Bool) (z : OrdinaryGraftContourSegment) :
    (prependDirection b z).visits = z.visits.map (fun q => (b :: q.1, q.2)) := by
  cases z with
  | patch q => cases q; rfl
  | child p U => simp only [prependDirection, visits, List.map_map, Function.comp_def]; rfl

private theorem patchVisits_prefix (b : Bool) (z : OrdinaryGraftContourSegment) :
    (prependDirection b z).patchVisits = z.patchVisits.map (fun q => (b :: q.1, q.2)) := by
  cases z with
  | patch q => cases q; rfl
  | child p U => rfl

theorem flatMap_visits_prefix (b : Bool) (l : List OrdinaryGraftContourSegment) :
    (l.map (prependDirection b)).flatMap visits =
      (l.flatMap visits).map (fun q => (b :: q.1, q.2)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.flatMap_cons, visits_prefix, List.map_append, ih]

theorem flatMap_patchVisits_prefix (b : Bool) (l : List OrdinaryGraftContourSegment) :
    (l.map (prependDirection b)).flatMap patchVisits =
      (l.flatMap patchVisits).map (fun q => (b :: q.1, q.2)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.flatMap_cons, patchVisits_prefix, List.map_append, ih]

private theorem length_le_flatMap_patchVisits (l : List OrdinaryGraftContourSegment) :
    l.length ≤ (l.flatMap patchVisits).length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases z <;> simp only [patchVisits, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] <;> omega

private theorem exists_previous_child_or_start (l : List OrdinaryGraftContourSegment) :
    ∃ left trail : List OrdinaryGraftContourSegment,
      l = left ++ trail ∧
      (left = [] ∨ ∃ (before : List OrdinaryGraftContourSegment) (p : List Bool) (U : AngleTree),
        left = before ++ [.child p U]) ∧
      ∀ z ∈ trail, ∃ q, z = .patch q := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, Or.inl rfl, by simp⟩
  | append_singleton l z ih =>
    cases z with
    | patch q =>
      obtain ⟨left, trail, hl, hLeft, hTrail⟩ := ih
      refine ⟨left, trail ++ [.patch q], by rw [← List.append_assoc, ← hl], hLeft, ?_⟩
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hTrail a ha
      · exact ⟨q, List.mem_singleton.mp ha⟩
    | child p U =>
      exact ⟨l ++ [.child p U], [], by simp, Or.inr ⟨l, p, U, rfl⟩, by simp⟩

private theorem patch_only_length (l : List OrdinaryGraftContourSegment)
    (h : ∀ z ∈ l, ∃ q, z = .patch q) : (l.flatMap visits).length = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨q, rfl⟩ := h z List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, visits, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    omega

private theorem child_visits_ends (p : List Bool) (U : AngleTree) :
    ∃ preceding, (OrdinaryGraftContourSegment.child p U).visits = preceding ++ [(p, false)] := by
  cases U with
  | nil => exact ⟨[(p, true)], by simp [visits, contourEdgeVisits]⟩
  | node x L R =>
    refine ⟨([([], true)] ++
      (contourEdgeVisits L).map (fun q : List Bool × Bool => (false :: q.1, q.2)) ++
      (contourEdgeVisits R).map (fun q : List Bool × Bool => (true :: q.1, q.2))).map
        (fun q : List Bool × Bool => (p ++ q.1, q.2)), ?_⟩
    simp only [visits, contourEdgeVisits, List.map_append, List.map_cons,
      List.map_nil, List.append_nil]

end OrdinaryGraftContourSegment

/-- In their true directed order, take full black-child visits and
single visits of the retained patch. Absence of a child retains the leaf. -/
def ordinaryGraftContourSegments :
    (s : Shape) → (LeafNodeIndex s → Option AngleTree) → List OrdinaryGraftContourSegment
  | .nil, children =>
      match children () with
      | none => [.patch ([], true), .patch ([], false)]
      | some U => [.child [] U]
  | .node () L R, children =>
      [.patch ([], true)] ++
        (ordinaryGraftContourSegments L (fun j => children (.inl j))).map
          (OrdinaryGraftContourSegment.prependDirection false) ++
        (ordinaryGraftContourSegments R (fun j => children (.inr j))).map
          (OrdinaryGraftContourSegment.prependDirection true) ++ [.patch ([], false)]

/-- Expanding the segments yields the exact binary DFS on the actual
grafted tree, with no change to its original directed visit tags. -/
theorem ordinaryGraftContourSegments_visits (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → Option AngleTree) :
    (ordinaryGraftContourSegments s children).flatMap OrdinaryGraftContourSegment.visits =
      contourEdgeVisits (filledAngleTree s x (fun j => (children j).getD .nil)) := by
  induction s with
  | nil =>
    cases h : children () with
    | none => simp [ordinaryGraftContourSegments, h, OrdinaryGraftContourSegment.visits,
        filledAngleTree, contourEdgeVisits]
    | some U =>
      simp only [ordinaryGraftContourSegments, h, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, OrdinaryGraftContourSegment.visits, filledAngleTree, Option.getD_some,
        List.nil_append]
      change (contourEdgeVisits U).map id = contourEdgeVisits U
      simp
  | node z L R ihL ihR =>
    cases z
    simp only [ordinaryGraftContourSegments, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, OrdinaryGraftContourSegment.visits, List.append_nil, filledAngleTree,
      contourEdgeVisits, OrdinaryGraftContourSegment.flatMap_visits_prefix]
    rw [ihL (leftCoordinates L R x) (fun j => children (Sum.inl j)),
      ihR (rightCoordinates L R x) (fun j => children (Sum.inr j))]

/-- Contracting only the true child interiors leaves the literal
original directed visitation word of the retained patch. -/
theorem ordinaryGraftContourSegments_patchVisits (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → Option AngleTree) :
    (ordinaryGraftContourSegments s children).flatMap OrdinaryGraftContourSegment.patchVisits =
      contourEdgeVisits (decode s x) := by
  induction s with
  | nil =>
    cases h : children () <;>
      simp [ordinaryGraftContourSegments, h, OrdinaryGraftContourSegment.patchVisits,
        decode, contourEdgeVisits]
  | node z L R ihL ihR =>
    cases z
    simp only [ordinaryGraftContourSegments, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, OrdinaryGraftContourSegment.patchVisits, List.append_nil, decode,
      contourEdgeVisits, OrdinaryGraftContourSegment.flatMap_patchVisits_prefix]
    rw [ihL (leftCoordinates L R x) (fun j => children (Sum.inl j)),
      ihR (rightCoordinates L R x) (fun j => children (Sum.inr j))]

/-- Every child segment belongs to an actual original grafting slot,
with that slot's exact address and whole inserted tree. -/
theorem ordinaryGraftContourSegments_child_mem (s : Shape)
    (children : LeafNodeIndex s → Option AngleTree) (p : List Bool) (U : AngleTree)
    (h : OrdinaryGraftContourSegment.child p U ∈ ordinaryGraftContourSegments s children) :
    ∃ j : LeafNodeIndex s, children j = some U ∧ p = nodeAddress s (embedLeafNode s j) := by
  induction s generalizing p with
  | nil =>
    cases hc : children () with
    | none => simp [ordinaryGraftContourSegments, hc] at h
    | some V =>
      simp only [ordinaryGraftContourSegments, hc, List.mem_singleton,
        OrdinaryGraftContourSegment.child.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(), hc, rfl⟩
  | node z L R ihL ihR =>
    cases z
    rw [ordinaryGraftContourSegments] at h
    simp only [List.mem_append, List.mem_singleton, List.mem_map,
      reduceCtorEq, false_or, or_false] at h
    rcases h with ⟨a, ha, ha'⟩ | ⟨a, ha, ha'⟩
    · cases a with
      | patch a => cases a; cases ha'
      | child a V =>
        cases ha'
        obtain ⟨j, hj, rfl⟩ := ihL _ _ ha
        exact ⟨Sum.inl j, hj, rfl⟩
    · cases a with
      | patch a => cases a; cases ha'
      | child a V =>
        cases ha'
        obtain ⟨j, hj, rfl⟩ := ihR _ _ ha
        exact ⟨Sum.inr j, hj, rfl⟩

private theorem flatMap_graftVisits_get_split (l : List OrdinaryGraftContourSegment)
    (i : ℕ) (q : List Bool × Bool)
    (h : (l.flatMap OrdinaryGraftContourSegment.visits)[i]? = some q) :
    ∃ (before : List OrdinaryGraftContourSegment) (z : OrdinaryGraftContourSegment)
      (after : List OrdinaryGraftContourSegment) (j : ℕ),
      l = before ++ z :: after ∧
      i = (before.flatMap OrdinaryGraftContourSegment.visits).length + j ∧
      z.visits[j]? = some q := by
  induction l generalizing i with
  | nil => simp at h
  | cons z l ih =>
    rw [List.flatMap_cons] at h
    by_cases hi : i < z.visits.length
    · rw [List.getElem?_append_left hi] at h
      exact ⟨[], z, l, i, rfl, (Nat.zero_add i).symm, h⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at h
      obtain ⟨before, v, after, j, hList, hIndex, hAt⟩ := ih _ h
      refine ⟨z :: before, v, after, j, by rw [List.cons_append, ← hList], ?_, hAt⟩
      rw [List.flatMap_cons, List.length_append]
      omega

/-- A visit outside all true child blocks is a genuine directed
retained-patch visit. The previous end of a complete black child, or
the start of this patch, is separated by fewer visits than the retained
patch's original directed contour length. -/
theorem ordinaryGraftContour_patch_visit_near_previous_boundary (s : Shape) (x : Coordinates s)
    (children : LeafNodeIndex s → Option AngleTree) (i : ℕ) (q : List Bool × Bool)
    (hAt : (contourEdgeVisits (filledAngleTree s x (fun j => (children j).getD .nil)))[i]? =
      some q)
    (hOutside : ∀ (p : List Bool) (U : AngleTree), OrdinaryGraftContourSegment.child p U ∈
      ordinaryGraftContourSegments s children → ¬ p <+: q.1) :
    q ∈ contourEdgeVisits (decode s x) ∧
      ∃ lo : ℕ, lo ≤ i ∧ i - lo < (contourEdgeVisits (decode s x)).length ∧
        (lo = 0 ∨ ∃ (p : List Bool) (U : AngleTree),
          OrdinaryGraftContourSegment.child p U ∈ ordinaryGraftContourSegments s children ∧
          (contourEdgeVisits (filledAngleTree s x (fun j => (children j).getD .nil)))[lo-1]? =
            some (p, false)) := by
  let S := ordinaryGraftContourSegments s children
  let expand := OrdinaryGraftContourSegment.visits
  let retain := OrdinaryGraftContourSegment.patchVisits
  let C := contourEdgeVisits (filledAngleTree s x (fun j => (children j).getD .nil))
  let P := contourEdgeVisits (decode s x)
  have hC : S.flatMap expand = C := ordinaryGraftContourSegments_visits s x children
  have hP : S.flatMap retain = P := ordinaryGraftContourSegments_patchVisits s x children
  obtain ⟨before, z, after, j, hList, hIndex, hz⟩ :=
    flatMap_graftVisits_get_split S i q (hC.symm ▸ hAt)
  cases z with
  | child p U =>
    have hMem : OrdinaryGraftContourSegment.child p U ∈ S := by
      rw [hList]
      exact List.mem_append_right _ List.mem_cons_self
    have hz' := List.mem_of_getElem? hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz'
    exact (hOutside p U hMem ⟨a.1, rfl⟩).elim
  | patch a =>
    cases j with
    | succ j => simp [OrdinaryGraftContourSegment.visits] at hz
    | zero =>
      have ha : a = q := Option.some.inj hz
      subst a
      have hMem : q ∈ P := by
        rw [← hP, hList, List.flatMap_append, List.flatMap_cons]
        simp [retain, OrdinaryGraftContourSegment.patchVisits]
      refine ⟨hMem, ?_⟩
      obtain ⟨left, trail, hCut, hLeft, hTrail⟩ :=
        OrdinaryGraftContourSegment.exists_previous_child_or_start before
      let lo := (left.flatMap expand).length
      have hI : i = lo + trail.length := by
        rw [hIndex, hCut, List.flatMap_append, List.length_append,
          OrdinaryGraftContourSegment.patch_only_length trail hTrail, Nat.add_zero]
      have hL : trail.length < P.length := by
        have hLen := OrdinaryGraftContourSegment.length_le_flatMap_patchVisits S
        change S.length ≤ (S.flatMap retain).length at hLen
        rw [hP, hList, hCut, List.length_append, List.length_append, List.length_cons] at hLen
        omega
      have hNear : i - lo < P.length := by omega
      refine ⟨lo, by omega, hNear, ?_⟩
      rcases hLeft with hZero | ⟨pre, p, U, hPrev⟩
      · exact Or.inl (by simp [lo, hZero])
      · right
        have hp : OrdinaryGraftContourSegment.child p U ∈ S := by
          rw [hList, hCut, hPrev]
          simp
        refine ⟨p, U, hp, ?_⟩
        obtain ⟨mid, hEnd⟩ := OrdinaryGraftContourSegment.child_visits_ends p U
        let head := pre.flatMap expand ++ mid
        have hLeftEnd : left.flatMap expand = head ++ [(p, false)] := by
          rw [hPrev, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          change pre.flatMap expand ++ (OrdinaryGraftContourSegment.child p U).visits = _
          rw [hEnd, List.append_assoc]
        have hLo : lo - 1 = head.length := by
          dsimp only [lo]
          rw [hLeftEnd, List.length_append, List.length_singleton]
          omega
        have hCS : C = head ++ ((p, false) :: (trail ++ .patch q :: after).flatMap expand) := by
          rw [← hC, hList, hCut, List.append_assoc, List.flatMap_append, hLeftEnd,
            List.append_assoc, List.singleton_append]
        change C[lo - 1]? = some (p, false)
        rw [hLo, hCS, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl

open Classical in
/-- The actual retained black children, read in their exact original
patch slots. Its absent option is the retained red leaf. -/
def ordinaryRootContourChildren (r : OrdinaryRootForest) (j : LeafNodeIndex r.1.1) :
    Option AngleTree :=
  if h : r.1.2 ≠ some j then some (decode (r.2.2 ⟨j, h⟩).1 (r.2.2 ⟨j, h⟩).2) else none

private theorem decode_eq_nil_of_shape {s : Shape} (x : Coordinates s) (h : s = .nil) :
    decode s x = .nil := by subst s; rfl

/-- The actual retained root and its complete black child angle trees,
when placed back in their original slots, have exactly the original
strict half-type angle tree. -/
theorem actual_ordinary_root_contour_fill (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    filledAngleTree r.1.1 r.2.1 (fun j => (ordinaryRootContourChildren r j).getD .nil) =
      decode t.val.1 t.val.2 := by
  obtain ⟨⟨s, x⟩, hStrict⟩ := t
  obtain ⟨⟨a, ha⟩, hFibre⟩ := actualOrdinaryFiniteGraftFibre_cover s x hStrict
  change graftLeafShapes a.skeleton a.children = s at ha
  subst s
  dsimp only
  have hRead : ordinaryRootReadout ⟨graftLeafShapes a.skeleton a.children, x⟩ =
      ordinaryRootReadoutAt (graftLeafShapes a.skeleton a.children) ⟨a, rfl⟩ x :=
    ordinaryRootReadout_eq_on_fibre _ ⟨a, rfl⟩ x hFibre
  rw [hRead]
  let P := splitGraftedLeaves a.skeleton a.children
  let r := ordinaryRootReadoutAt (graftLeafShapes a.skeleton a.children) ⟨a, rfl⟩ x
  change filledAngleTree a.skeleton (P x).1 (fun j => (ordinaryRootContourChildren r j).getD .nil) =
    decode (graftLeafShapes a.skeleton a.children) x
  have hFull := decode_splitGraftedLeaves_symm a.skeleton (P x).1 a.children (P x).2
  change decode (graftLeafShapes a.skeleton a.children) (P.symm (P x)) = _ at hFull
  rw [P.symm_apply_apply] at hFull
  rw [hFull]
  congr 1
  funext j
  by_cases hj : a.red ≠ some j
  · have h : r.1.2 ≠ some j := hj
    unfold ordinaryRootContourChildren
    rw [dite_eq_left h]
    rfl
  · have hRed : a.red = some j := not_ne_iff.mp hj
    have h : ¬ r.1.2 ≠ some j := hj
    unfold ordinaryRootContourChildren
    rw [dite_eq_right h]
    exact (decode_eq_nil_of_shape ((P x).2 j) (a.redNil j hRed)).symm

private theorem actual_ordinary_root_contour_child_segment (r : OrdinaryRootForest)
    (p : List Bool) (U : AngleTree)
    (h : OrdinaryGraftContourSegment.child p U ∈
      ordinaryGraftContourSegments r.1.1 (ordinaryRootContourChildren r)) :
    ∃ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
      p = ordinaryRootBlackChildAddress r j ∧ U = decode (r.2.2 j).1 (r.2.2 j).2 := by
  obtain ⟨j, hj, ha⟩ := ordinaryGraftContourSegments_child_mem _ _ _ _ h
  by_cases hBlack : r.1.2 ≠ some j
  · unfold ordinaryRootContourChildren at hj
    rw [dite_eq_left hBlack] at hj
    exact ⟨⟨j, hBlack⟩, ha, (Option.some.inj hj).symm⟩
  · unfold ordinaryRootContourChildren at hj
    rw [dite_eq_right hBlack] at hj
    contradiction

/-- Away from all complete child blocks, an original physical visit is
a directed visit of the actual root patch. Its preceding boundary is
the start of the actual root or the exact return of an actual black child. -/
theorem actual_ordinary_root_patch_visit_near_previous_boundary
    (t : StrictFiniteTree (Real.pi / 2)) (i : ℕ) (q : List Bool × Bool)
    (hAt : (finiteContourEdgeVisits t.val)[i]? = some q) :
    let r := ordinaryRootReadout t.val
    (∀ j : OrdinaryRootBlackSlot r.1.1 r.1.2, ¬ ordinaryRootBlackChildAddress r j <+: q.1) →
    q ∈ contourEdgeVisits (decode r.1.1 r.2.1) ∧
      ∃ lo : ℕ, lo ≤ i ∧ i - lo < (contourEdgeVisits (decode r.1.1 r.2.1)).length ∧
        (lo = 0 ∨ ∃ j : OrdinaryRootBlackSlot r.1.1 r.1.2,
          lo = contourExitIndex (decode t.val.1 t.val.2)
            (ordinaryRootBlackChildAddress r j) + 1) := by
  intro r hOutside
  have hFill := actual_ordinary_root_contour_fill t
  change filledAngleTree r.1.1 r.2.1 (fun j => (ordinaryRootContourChildren r j).getD .nil) =
    decode t.val.1 t.val.2 at hFill
  have hAt' : (contourEdgeVisits
      (filledAngleTree r.1.1 r.2.1 (fun j => (ordinaryRootContourChildren r j).getD .nil)))[i]? =
      some q := by rwa [hFill]
  have hOut (p : List Bool) (U : AngleTree)
      (h : OrdinaryGraftContourSegment.child p U ∈
        ordinaryGraftContourSegments r.1.1 (ordinaryRootContourChildren r)) : ¬ p <+: q.1 := by
    obtain ⟨j, rfl, _⟩ := actual_ordinary_root_contour_child_segment r p U h
    exact hOutside j
  obtain ⟨hMem, lo, hLo, hNear, hLast⟩ :=
    ordinaryGraftContour_patch_visit_near_previous_boundary r.1.1 r.2.1
      (ordinaryRootContourChildren r) i q hAt' hOut
  refine ⟨hMem, lo, hLo, hNear, ?_⟩
  by_cases hZero : lo = 0
  · exact Or.inl hZero
  · right
    rcases hLast.resolve_left hZero with ⟨p, U, hChild, hJ⟩
    obtain ⟨j, rfl, _⟩ := actual_ordinary_root_contour_child_segment r p U hChild
    rw [hFill] at hJ
    obtain ⟨hLt, hGet⟩ := List.getElem?_eq_some_iff.mp hJ
    have hExit : contourExitIndex (decode t.val.1 t.val.2) (ordinaryRootBlackChildAddress r j) =
        lo - 1 := by
      unfold contourExitIndex
      simpa only [hGet] using (contourEdgeVisits_nodup _).idxOf_getElem (lo - 1) hLt
    exact ⟨j, by omega⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
