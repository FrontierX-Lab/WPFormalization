import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalContourPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeTurns

/-! The original physical corner turn fixes the unique old-root and
folded-leaf corners, and cycles the three actual corners of a cubic
vertex in the native ordered tree contour. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common FirstCut CyclicReroot WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot

private theorem physicalVisit_injective (t : FiniteTree) :
    Function.Injective (physicalContourVisit t) := by
  have hn : (finiteContourEdgeVisits t).Nodup := contourEdgeVisits_nodup _
  intro i j h
  apply Fin.ext
  have hi : (finiteContourEdgeVisits t).idxOf (physicalContourVisit t i) = i.val :=
    hn.idxOf_getElem i.val i.isLt
  have hj : (finiteContourEdgeVisits t).idxOf (physicalContourVisit t j) = j.val :=
    hn.idxOf_getElem j.val j.isLt
  rw [h, hj] at hi
  exact hi.symm

/-- The corner permutation used before sorting the incoming successor
darts, on the native contour's actual ranks. -/
def physicalContourCornerTurn (t : FiniteTree) : Equiv.Perm (PhysicalContourRank t) :=
  (finRotate (finiteContourEdgeVisits t).length).symm.trans (physicalContourEdgeFlip t)

theorem physicalOppositeCornerPairing_cornerTurn (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
    (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1) :
    (physicalOppositeCornerPairing t label hlabel).cornerTurn (physicalFiniteLabelledContour t label hlabel) =
      physicalContourCornerTurn t := rfl

private theorem physicalContourNext_finRotate (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourNext t i = finRotate (finiteContourEdgeVisits t).length i := by
  let c := physicalFiniteLabelledContour t (fun _ => 0) (fun _ _ _ => by omega)
  exact (c.finRotate_eq_wrap_succ i).symm

theorem physicalContourCornerTurn_next (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourCornerTurn t (physicalContourNext t i) = physicalContourEdgeFlip t i := by
  rw [physicalContourNext_finRotate, physicalContourCornerTurn,
    Equiv.trans_apply, Equiv.symm_apply_apply]

theorem physicalContourCornerTurn_preserves_vertex (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourStartVertex t (physicalContourCornerTurn t i) = physicalContourStartVertex t i := by
  obtain ⟨j, rfl⟩ := (finRotate (finiteContourEdgeVisits t).length).surjective i
  rw [← physicalContourNext_finRotate t j, physicalContourCornerTurn_next,
    physicalContourNext_start_eq_end, physicalContourEdgeFlip_start_eq_end]

/-- The only outgoing corner at the old root is the first entering
visit of its incoming edge. -/
theorem physicalContour_start_oldRoot_iff (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalContourStartVertex t i = rootVertex (.inl t) ↔ physicalContourVisit t i = ([], true) := by
  constructor
  · intro h
    have hv : contourVisitStart (physicalContourVisit t i) = none := congrArg Subtype.val h
    rcases hq : physicalContourVisit t i with ⟨p, d⟩
    rw [hq] at hv
    cases d
    · change some p = none at hv
      contradiction
    · cases p with
      | nil => rfl
      | cons b q =>
          change some ((b :: q).dropLast) = none at hv
          contradiction
  · intro h
    apply Subtype.ext
    change contourVisitStart (physicalContourVisit t i) = none
    rw [h]
    rfl

private theorem physicalContourVisitStart_append (p : List Bool) (b : Bool) :
    contourVisitStart (p ++ [b], true) = some p := by
  cases p with
  | nil => rfl
  | cons a q =>
      change some (((a :: q) ++ [b]).dropLast) = some (a :: q)
      rw [List.dropLast_concat]

/-- At an addressed vertex, the contour either returns on its original
incoming edge or enters one of its immediate children. -/
theorem physicalContour_start_address_iff (t : FiniteTree) (p : List Bool) (i : PhysicalContourRank t) :
    (physicalContourStartVertex t i).val = some p ↔
      physicalContourVisit t i = (p, false) ∨
        ∃ b, physicalContourVisit t i = (p ++ [b], true) := by
  change contourVisitStart (physicalContourVisit t i) = some p ↔ _
  constructor
  · intro h
    rcases hq : physicalContourVisit t i with ⟨q, d⟩
    rw [hq] at h
    cases d
    · change some q = some p at h
      exact Or.inl (congrArg (fun r => (r, false)) (Option.some.inj h))
    · cases q using List.reverseRecOn with
      | nil =>
          change none = some p at h
          contradiction
      | append_singleton q b =>
          rw [physicalContourVisitStart_append] at h
          exact Or.inr ⟨b, congrArg (fun r => (r ++ [b], true)) (Option.some.inj h)⟩
  · rintro (h | ⟨b, h⟩)
    · rw [h]
      rfl
    · rw [h, physicalContourVisitStart_append]

private theorem fold_leaf_has_no_child (T : AngleTree) (p : List Bool) (b : Bool)
    (h : treeAfter T p = some .nil) : treeAfter T (p ++ [b]) = none := by
  unfold treeAfter
  rw [List.foldl_append]
  change (treeAfter T p).bind (treeChild b) = none
  rw [h]
  rfl

/-- A folded leaf has just the return corner of its incoming edge. -/
theorem physicalContour_start_folded_leaf_iff (t : FiniteTree) (p : List Bool)
    (hleaf : treeAfter (decode t.1 t.2) p = some .nil) (i : PhysicalContourRank t) :
    (physicalContourStartVertex t i).val = some p ↔ physicalContourVisit t i = (p, false) := by
  rw [physicalContour_start_address_iff]
  constructor
  · rintro (h | ⟨b, h⟩)
    · exact h
    · have hv := physicalContourVisit_valid t i
      rw [h] at hv
      have hmem := (finiteContourAddresses_iff t (p ++ [b])).mpr hv
      have hvalid := (mem_contourAddresses_iff (decode t.1 t.2) (p ++ [b])).mp hmem
      rw [fold_leaf_has_no_child _ _ _ hleaf] at hvalid
      contradiction
  · exact Or.inl

theorem physicalContourCornerTurn_fixes_oldRoot (t : FiniteTree) (i : PhysicalContourRank t)
    (h : physicalContourStartVertex t i = rootVertex (.inl t)) :
    physicalContourCornerTurn t i = i := by
  apply physicalVisit_injective t
  have hx := physicalContourCornerTurn_preserves_vertex t i
  rw [(physicalContour_start_oldRoot_iff t _).mp (hx.trans h), (physicalContour_start_oldRoot_iff t i).mp h]

theorem physicalContourCornerTurn_fixes_folded_leaf (t : FiniteTree) (p : List Bool)
    (hleaf : treeAfter (decode t.1 t.2) p = some .nil) (i : PhysicalContourRank t)
    (h : (physicalContourStartVertex t i).val = some p) :
    physicalContourCornerTurn t i = i := by
  apply physicalVisit_injective t
  have hx := congrArg Subtype.val (physicalContourCornerTurn_preserves_vertex t i)
  rw [(physicalContour_start_folded_leaf_iff t p hleaf _).mp (hx.trans h),
    (physicalContour_start_folded_leaf_iff t p hleaf i).mp h]

private def flipVisitDirection (q : List Bool × Bool) : List Bool × Bool := (q.1, !q.2)

private def reverseDirectedVisits (l : List (List Bool × Bool)) : List (List Bool × Bool) :=
  l.reverse.map flipVisitDirection

private theorem reverseDirectedVisits_involutive (l : List (List Bool × Bool)) :
    reverseDirectedVisits (reverseDirectedVisits l) = l := by
  have h : flipVisitDirection ∘ flipVisitDirection = id := by
    funext q
    rcases q with ⟨p, d⟩
    cases d <;> rfl
  rw [reverseDirectedVisits, reverseDirectedVisits, ← List.map_reverse, List.reverse_reverse,
    List.map_map, h, List.map_id]

private theorem physical_infix_of_opposite_infix {T : AngleTree} {q r : List Bool × Bool}
    (h : [q, r] <:+: contourOppositeVisits T) :
    [flipVisitDirection r, flipVisitDirection q] <:+: contourEdgeVisits T := by
  obtain ⟨pre, post, h⟩ := h
  have hop : contourOppositeVisits T = reverseDirectedVisits (contourEdgeVisits T) :=
    contourOppositeVisits_eq_reverse T
  have he := congrArg reverseDirectedVisits h
  rw [hop, reverseDirectedVisits_involutive] at he
  exact ⟨reverseDirectedVisits post, reverseDirectedVisits pre,
    by simpa only [reverseDirectedVisits, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.map_append, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
      List.cons_append] using he⟩

/-- Around a native cubic address the left-first traversal has the
three consecutive turns obtained from the exact reversed traversal. -/
theorem physicalContour_cubic_visit_turns (t : FiniteTree) (p : List Bool)
    {L R : AngleTree} {ab : ℝ × ℝ}
    (h : treeAfter (decode t.1 t.2) p = some (.node ab L R)) :
    [(p, true), (p ++ [false], true)] <:+: finiteContourEdgeVisits t ∧
      [(p ++ [false], false), (p ++ [true], true)] <:+: finiteContourEdgeVisits t ∧
      [(p ++ [true], false), (p, false)] <:+: finiteContourEdgeVisits t := by
  obtain ⟨h₁, h₂, h₃⟩ := contourOppositeVisits_cubic_turns h
  exact ⟨physical_infix_of_opposite_infix h₃, physical_infix_of_opposite_infix h₂,
    physical_infix_of_opposite_infix h₁⟩

private theorem physicalContour_realize_pair (t : FiniteTree) (q r : List Bool × Bool)
    (h : [q, r] <:+: finiteContourEdgeVisits t) :
    ∃ i : PhysicalContourRank t, physicalContourVisit t i = q ∧
      physicalContourVisit t (physicalContourNext t i) = r := by
  obtain ⟨pre, post, h⟩ := h
  have hlist : finiteContourEdgeVisits t = pre ++ (q :: r :: post) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h.symm
  have hn : pre.length + 1 < (finiteContourEdgeVisits t).length := by
    rw [hlist, List.length_append]
    simp only [List.length_cons]
    omega
  let i : PhysicalContourRank t := ⟨pre.length, by omega⟩
  let j : PhysicalContourRank t := ⟨pre.length + 1, hn⟩
  have hq : (finiteContourEdgeVisits t)[pre.length]? = some q := by
    rw [hlist, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hr : (finiteContourEdgeVisits t)[pre.length + 1]? = some r := by
    rw [hlist, List.getElem?_append_right (show pre.length ≤ pre.length + 1 by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [List.getElem?_eq_getElem i.isLt] at hq
  rw [List.getElem?_eq_getElem j.isLt] at hr
  have hij : physicalContourNext t i = j := Fin.ext (Nat.mod_eq_of_lt hn)
  refine ⟨i, Option.some.inj hq, ?_⟩
  rw [hij]
  exact Option.some.inj hr

private theorem physicalCornerTurn_of_visit_pair (t : FiniteTree)
    {q r : List Bool × Bool} (h : [q, r] <:+: finiteContourEdgeVisits t)
    {i j : PhysicalContourRank t} (hi : physicalContourVisit t i = r)
    (hj : physicalContourVisit t j = flipVisitDirection q) :
    physicalContourCornerTurn t i = j := by
  obtain ⟨k, hk, hnext⟩ := physicalContour_realize_pair t q r h
  have hki := physicalVisit_injective t (hnext.trans hi.symm)
  have hkj : physicalContourEdgeFlip t k = j := by
    apply physicalVisit_injective t
    rw [physicalContourEdgeFlip_visit, hk, hj]
    rfl
  rw [← hki, physicalContourCornerTurn_next, hkj]

/-- A cubic vertex has exactly its left entry, parent return and right
entry in one native corner cycle, in that cyclic order. -/
theorem physicalContourCornerTurn_cubic (t : FiniteTree) (p : List Bool)
    {L R : AngleTree} {ab : ℝ × ℝ}
    (h : treeAfter (decode t.1 t.2) p = some (.node ab L R)) :
    ∃ (left back right : PhysicalContourRank t),
      physicalContourCornerTurn t left = back ∧
      physicalContourCornerTurn t back = right ∧
      physicalContourCornerTurn t right = left ∧
      ∀ i, (physicalContourStartVertex t i).val = some p ↔ i = left ∨ i = back ∨ i = right := by
  obtain ⟨h₁, h₂, h₃⟩ := physicalContour_cubic_visit_turns t p h
  obtain ⟨a, _, hLeft⟩ := physicalContour_realize_pair t _ _ h₁
  obtain ⟨b, _, hRight⟩ := physicalContour_realize_pair t _ _ h₂
  obtain ⟨d, _, hBack⟩ := physicalContour_realize_pair t _ _ h₃
  let left := physicalContourNext t a
  let right := physicalContourNext t b
  let back := physicalContourNext t d
  refine ⟨left, back, right, physicalCornerTurn_of_visit_pair t h₁ hLeft hBack,
    physicalCornerTurn_of_visit_pair t h₃ hBack hRight,
    physicalCornerTurn_of_visit_pair t h₂ hRight hLeft, ?_⟩
  intro i
  rw [physicalContour_start_address_iff]
  constructor
  · rintro (hi | ⟨b, hi⟩)
    · exact Or.inr (Or.inl (physicalVisit_injective t (hi.trans hBack.symm)))
    · cases b
      · exact Or.inl (physicalVisit_injective t (hi.trans hLeft.symm))
      · exact Or.inr (Or.inr (physicalVisit_injective t (hi.trans hRight.symm)))
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨false, hLeft⟩
    · exact Or.inl hBack
    · exact Or.inr ⟨true, hRight⟩

/-- The cycles of the original corner turn are exactly the actual
vertices, with all corners of a vertex reached in at most two steps. -/
theorem physicalContourCornerTurn_orbit_iff_vertex (t : FiniteTree) (i j : PhysicalContourRank t) :
    (∃ m, m < 3 ∧ ((physicalContourCornerTurn t : PhysicalContourRank t → PhysicalContourRank t)^[m]) i = j) ↔
      physicalContourStartVertex t i = physicalContourStartVertex t j := by
  let turn : PhysicalContourRank t → PhysicalContourRank t := physicalContourCornerTurn t
  constructor
  · rintro ⟨m, hm, rfl⟩
    clear hm
    symm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Function.iterate_succ_apply', physicalContourCornerTurn_preserves_vertex, ih]
  · intro h
    have hv := congrArg Subtype.val h
    cases hp : (physicalContourStartVertex t i).val with
    | none =>
        have hi := (physicalContour_start_oldRoot_iff t i).mp (Subtype.ext hp)
        have hj := (physicalContour_start_oldRoot_iff t j).mp (Subtype.ext (hv.symm.trans hp))
        exact ⟨0, by omega, physicalVisit_injective t (hi.trans hj.symm)⟩
    | some p =>
        have hj : (physicalContourStartVertex t j).val = some p := hv.symm.trans hp
        have hv' := (physicalContourStartVertex t i).property
        rw [hp] at hv'
        have hmem := (finiteContourAddresses_iff t p).mpr hv'
        have he := (mem_contourAddresses_iff (decode t.1 t.2) p).mp hmem
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp he
        cases T with
        | nil =>
            have hI := (physicalContour_start_folded_leaf_iff t p hT i).mp hp
            have hJ := (physicalContour_start_folded_leaf_iff t p hT j).mp hj
            exact ⟨0, by omega, physicalVisit_injective t (hI.trans hJ.symm)⟩
        | node ab L R =>
            obtain ⟨left, back, right, hL, hB, hR, hcorners⟩ := physicalContourCornerTurn_cubic t p hT
            have hI := (hcorners i).mp hp
            have hJ := (hcorners j).mp hj
            rcases hI with rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl
            all_goals
              first
              | exact ⟨0, by omega, rfl⟩
              | exact ⟨1, by omega, by first | exact hL | exact hB | exact hR⟩
              | refine ⟨2, by omega, ?_⟩
                change turn (turn _) = _
                simp only [turn, hL, hB, hR]

end WP.V5.Brownian.BC
