import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalContourPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalAddressTurns
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalPortTurn
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Incidence

/-! Consecutive physical visits follow the indexed turn of the actual
sewn edge, so rotating its root acts on the same contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry FiniteForestGeometry

/-- The original periodic contour makes a true interior turn or crosses
the seam at its actual implicit leaf. -/
theorem physicalContourNext_addressTurn (t : FiniteTree) (i : PhysicalContourRank t) :
    PhysicalAddressTurn (decode t.1 t.2) (physicalContourVisit t i)
        (physicalContourVisit t (physicalContourNext t i)) ∨
      physicalContourVisit t i = ([], false) ∧
        physicalContourVisit t (physicalContourNext t i) = ([], true) := by
  by_cases hi : i.val + 1 < (finiteContourEdgeVisits t).length
  · left
    have hn : physicalContourNext t i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hn]
    exact List.isChain_iff_getElem.mp
      (contourEdgeVisits_physicalAddressTurn_chain (decode t.1 t.2)) i.val hi
  · right
    have hx : i.val + 1 = (finiteContourEdgeVisits t).length := by have h := i.isLt; omega
    have hpos : 0 < (finiteContourEdgeVisits t).length := i.isLt.bot_lt
    have hn : physicalContourNext t i = ⟨0, hpos⟩ :=
      Fin.ext (by change (i.val+1) % (finiteContourEdgeVisits t).length = 0; rw [hx, Nat.mod_self])
    obtain ⟨hFirst, hLast⟩ := contourEdgeVisits_head_last (decode t.1 t.2)
    change (finiteContourEdgeVisits t).head? = _ at hFirst
    change (finiteContourEdgeVisits t).getLast? = _ at hLast
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at hFirst
    have hIndex : (finiteContourEdgeVisits t).length - 1 = i.val := by omega
    rw [List.getLast?_eq_getElem?, hIndex, List.getElem?_eq_getElem i.isLt] at hLast
    rw [hn]
    exact ⟨Option.some.inj hLast, Option.some.inj hFirst⟩

private def parentSide (p : List Bool) : Fin 3 :=
  match p.getLast? with
  | none => 0
  | some false => 1
  | some true => 2

private theorem parentSide_append (p : List Bool) (b : Bool) :
    parentSide (p ++ [b]) = if b then 2 else 1 := by
  cases b <;> simp [parentSide]

private theorem contourVisitStart_append (p : List Bool) (b : Bool) :
    contourVisitStart (p ++ [b], true) = some p := by
  cases p with
  | nil => rfl
  | cons a p =>
    change some (((a :: p) ++ [b]).dropLast) = some (a :: p)
    rw [List.dropLast_concat]

private theorem contourVisitEnd_reverse (p : List Bool) :
    contourVisitEnd (p, false) = contourVisitStart (p, true) := rfl

/-- The original outgoing side of a physical contour visit, in its
actual finite chart. -/
def physicalContourIndexedDart (t : FiniteTree) (i : PhysicalContourRank t) :
    VertexIndex t.1 × Fin 3 :=
  let q := physicalContourVisit t i
  ((vertexIndexEquiv t).symm (physicalContourStartVertex t i),
    if q.2 then parentSide q.1 else 0)

private def physicalContourArrivalPort (t : FiniteTree) (i : PhysicalContourRank t) : Fin 3 :=
  let q := physicalContourVisit t i
  if q.2 then 0 else parentSide q.1

private theorem actualPhysicalPair (t : FiniteTree) (i : PhysicalContourRank t) :
    indexedPaired t.1 (physicalContourIndexedDart t i).1
      (physicalContourIndexedDart t i).2
      ((vertexIndexEquiv t).symm (physicalContourEndVertex t i))
      (physicalContourArrivalPort t i) := by
  let v := physicalContourStartVertex t i
  let u := physicalContourEndVertex t i
  apply (actual_Paired_indexed t _ _ _ _).mp
  simp only [physicalContourIndexedDart, physicalContourArrivalPort, Equiv.apply_symm_apply]
  change Paired (.inl t) v _ u _
  rcases hq : physicalContourVisit t i with ⟨p, b⟩
  have hv : v.val = contourVisitStart (p, b) := by
    change contourVisitStart (physicalContourVisit t i) = _
    rw [hq]
  have hu : u.val = contourVisitEnd (p, b) := by
    change contourVisitEnd (physicalContourVisit t i) = _
    rw [hq]
  cases p using List.reverseRecOn with
  | nil =>
    cases b
    · exact .inr ⟨rfl, [], hv, .inl ⟨rfl, hu, rfl⟩⟩
    · exact .inl ⟨rfl, [], hu, .inl ⟨rfl, hv, rfl⟩⟩
  | append_singleton p b' =>
    rw [parentSide_append]
    cases b
    · exact .inr ⟨rfl, p ++ [b'], hv, .inr
        ⟨p, b', rfl, hu.trans ((contourVisitEnd_reverse _).trans
          (contourVisitStart_append _ _)), rfl⟩⟩
    · exact .inl ⟨rfl, p ++ [b'], hu, .inr
        ⟨p, b', rfl, hv.trans (contourVisitStart_append _ _), rfl⟩⟩

theorem physicalContourIndexedDart_active (t : FiniteTree) (i : PhysicalContourRank t) :
    hasIndexedContourPort t.1 (physicalContourIndexedDart t i).1
      (physicalContourIndexedDart t i).2 :=
  ⟨_, _, actualPhysicalPair t i⟩

/-- The opposite contour visit is the other indexed end of the same
original sewn edge. -/
theorem physicalContourIndexedDart_pair_flip (t : FiniteTree) (i : PhysicalContourRank t) :
    let a := physicalContourIndexedDart t i
    let b := physicalContourIndexedDart t (physicalContourEdgeFlip t i)
    indexedPaired t.1 a.1 a.2 b.1 b.2 := by
  intro a b
  have hV : b.1 = (vertexIndexEquiv t).symm (physicalContourEndVertex t i) :=
    congrArg (vertexIndexEquiv t).symm (physicalContourEdgeFlip_start_eq_end t i)
  have hPort : b.2 = physicalContourArrivalPort t i := by
    change (if (physicalContourVisit t (physicalContourEdgeFlip t i)).2 then
      parentSide (physicalContourVisit t (physicalContourEdgeFlip t i)).1 else 0) = _
    rw [physicalContourEdgeFlip_visit]
    unfold physicalContourArrivalPort
    rcases physicalContourVisit t i with ⟨p, d⟩
    cases d <;> rfl
  rw [hV, hPort]
  exact actualPhysicalPair t i

private theorem departurePortAddress_injective {p q : List Bool} {a b : Bool}
    (hV : contourVisitStart (p, a) = contourVisitStart (q, b))
    (hP : (if a then parentSide p else 0) = (if b then parentSide q else 0)) :
    (p, a) = (q, b) := by
  cases a
  · cases b
    · exact Prod.ext (Option.some.inj hV) rfl
    · cases q using List.reverseRecOn with
      | nil => cases hV
      | append_singleton q c =>
        change (0 : Fin 3) = parentSide (q ++ [c]) at hP
        rw [parentSide_append] at hP
        cases c <;> contradiction
  · cases b
    · cases p using List.reverseRecOn with
      | nil => cases hV
      | append_singleton p c =>
        change parentSide (p ++ [c]) = (0 : Fin 3) at hP
        rw [parentSide_append] at hP
        cases c <;> contradiction
    · cases p using List.reverseRecOn with
      | nil =>
        cases q using List.reverseRecOn with
        | nil => rfl
        | append_singleton q c =>
          rw [contourVisitStart_append] at hV
          cases hV
      | append_singleton p c =>
        cases q using List.reverseRecOn with
        | nil =>
          rw [contourVisitStart_append] at hV
          cases hV
        | append_singleton q d =>
          rw [contourVisitStart_append, contourVisitStart_append] at hV
          obtain rfl := Option.some.inj hV
          change parentSide (p ++ [c]) = parentSide (p ++ [d]) at hP
          rw [parentSide_append, parentSide_append] at hP
          cases c <;> cases d <;> first |rfl| contradiction

/-- The exact original visit is determined by its finite outgoing side. -/
theorem physicalContourIndexedDart_injective (t : FiniteTree) :
    Function.Injective (physicalContourIndexedDart t) := by
  intro i j hij
  have hV : contourVisitStart (physicalContourVisit t i) =
      contourVisitStart (physicalContourVisit t j) :=
    congrArg Subtype.val ((vertexIndexEquiv t).symm.injective (congrArg Prod.fst hij))
  have hP := congrArg Prod.snd hij
  rcases hi : physicalContourVisit t i with ⟨p, a⟩
  rcases hj : physicalContourVisit t j with ⟨q, b⟩
  rw [hi, hj] at hV
  simp only [physicalContourIndexedDart, hi, hj] at hP
  have hSame : physicalContourVisit t i = physicalContourVisit t j := by
    rw [hi, hj]
    exact departurePortAddress_injective hV hP
  apply Fin.ext
  have hn : (finiteContourEdgeVisits t).Nodup := contourEdgeVisits_nodup _
  have hI := hn.idxOf_getElem i.val i.isLt
  have hJ := hn.idxOf_getElem j.val j.isLt
  change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t i) = i.val at hI
  change (finiteContourEdgeVisits t).idxOf (physicalContourVisit t j) = j.val at hJ
  rw [hSame, hJ] at hI
  exact hI.symm

private theorem physicalEndLeaf (t : FiniteTree) (i : PhysicalContourRank t)
    {p : List Bool} (hi : physicalContourVisit t i = (p, true))
    (h : treeAfter (decode t.1 t.2) p = some .nil) :
    IsLeaf (.inl t) (physicalContourEndVertex t i) := by
  have hp : (physicalContourEndVertex t i).val = some p := by
    change contourVisitEnd (physicalContourVisit t i) = _
    rw [hi]
    rfl
  unfold IsLeaf vertexAngles
  rw [hp]
  change (trace (.inl t) p).bind (fun q => nodeAngles (.inl t) q.1) = none
  rw [nodeAngles_projectTraceTree, projectTraceTree_trace, h]
  rfl

private theorem physicalEndLeaf_root (t : FiniteTree) (i : PhysicalContourRank t)
    (h : physicalContourVisit t i = ([], false)) :
    IsLeaf (.inl t) (physicalContourEndVertex t i) := by
  have hr : (physicalContourEndVertex t i).val = none := by
    change contourVisitEnd (physicalContourVisit t i) = _
    rw [h]
    rfl
  simp [IsLeaf, vertexAngles, hr]

private theorem nextIndexedContourPort_leaf_zero (t : FiniteTree) (v : Vertex (.inl t))
    (h : IsLeaf (.inl t) v) :
    nextIndexedContourPort t.1 ((vertexIndexEquiv t).symm v) 0 = 0 := by
  classical
  have hNo : ¬ hasIndexedContourPort t.1 ((vertexIndexEquiv t).symm v) (0+1) := by
    rintro ⟨w, k, hk⟩
    have hv := (actual_Paired_indexed t _ _ _ _).mpr hk
    rw [Equiv.apply_symm_apply] at hv
    have hPort := finite_leaf_paired_zero t v _ _ _ h hv
    exact (by decide : (0 + 1 : Fin 3) ≠ 0) hPort
  rw [nextIndexedContourPort, ite_eq_right hNo]

private theorem indexedTurn_at_nextActive (t : FiniteTree) (i : PhysicalContourRank t)
    (h : (physicalContourIndexedDart t (physicalContourNext t i)).2 =
      physicalContourArrivalPort t i + 1) :
    (physicalContourIndexedDart t (physicalContourNext t i)).2 =
      nextIndexedContourPort t.1 (physicalContourIndexedDart t (physicalContourNext t i)).1
        (physicalContourArrivalPort t i) := by
  classical
  have ha := physicalContourIndexedDart_active t (physicalContourNext t i)
  rw [h] at ha
  rw [h, nextIndexedContourPort, ite_eq_left ha]

/-- Two consecutive physical visits execute the original cyclic port
turn, including the turn at either kind of actual leaf. -/
theorem physicalContourIndexedTurn_next (t : FiniteTree) (i : PhysicalContourRank t) :
    indexedContourTurn t.1 (physicalContourIndexedDart t i)
      (physicalContourIndexedDart t (physicalContourNext t i)) := by
  let a := physicalContourArrivalPort t i
  let j := physicalContourNext t i
  change ∃ k, indexedPaired t.1 (physicalContourIndexedDart t i).1
    (physicalContourIndexedDart t i).2 (physicalContourIndexedDart t j).1 k ∧ _
  have hEnd : (physicalContourIndexedDart t j).1 =
      (vertexIndexEquiv t).symm (physicalContourEndVertex t i) :=
    congrArg (vertexIndexEquiv t).symm (physicalContourNext_start_eq_end t i)
  refine ⟨a, hEnd ▸ actualPhysicalPair t i, ?_⟩
  have hLeaf (h : IsLeaf (.inl t) (physicalContourEndVertex t i))
      (ha : a = 0) (hj : (physicalContourIndexedDart t j).2 = 0) :
      (physicalContourIndexedDart t j).2 =
        nextIndexedContourPort t.1 (physicalContourIndexedDart t j).1 a := by
    rw [hj, ha, hEnd, nextIndexedContourPort_leaf_zero t _ h]
  rcases physicalContourNext_addressTurn t i with hTurn | ⟨hi, hj⟩
  · cases hi : physicalContourVisit t i
    cases hj : physicalContourVisit t j
    change PhysicalAddressTurn (decode t.1 t.2) _ _ at hTurn
    change physicalContourVisit t (physicalContourNext t i) = _ at hj
    rw [hi, hj] at hTurn
    cases hTurn with
    | leaf p h =>
      exact hLeaf (physicalEndLeaf t i hi h) (by simp [a, physicalContourArrivalPort, hi])
        (by simp [physicalContourIndexedDart, j, hj])
    | descend p ab L R h =>
      apply indexedTurn_at_nextActive
      simp [physicalContourIndexedDart, physicalContourArrivalPort, hi, hj, parentSide_append]
    | cross p =>
      apply indexedTurn_at_nextActive
      simp [physicalContourIndexedDart, physicalContourArrivalPort, hi, hj, parentSide_append]
    | ascend p =>
      apply indexedTurn_at_nextActive
      simp [physicalContourIndexedDart, physicalContourArrivalPort, hi, hj, parentSide_append]
  · exact hLeaf (physicalEndLeaf_root t i hi) (by simp [a, physicalContourArrivalPort, hi, parentSide])
      (by simp [physicalContourIndexedDart, j, hj, parentSide])

end WP.V5.Brownian.BC
