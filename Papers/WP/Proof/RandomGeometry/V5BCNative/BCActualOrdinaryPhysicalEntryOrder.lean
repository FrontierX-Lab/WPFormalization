import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalLeafPrefix

/-! The ordinary preorder uses the very same order as the corresponding
descending visits in the original binary contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC

open Common CyclicReroot VertexRoot WP.V5.Brownian.BC.Geometry

/-- Lexicographic order on the physical binary addresses visited left first. -/
abbrev PhysicalAddressLex : List Bool → List Bool → Prop :=
  List.Lex (fun a b => a = false ∧ b = true)

private theorem treeAfter_nil_cons_entry_order (b : Bool) (p : List Bool) :
    treeAfter (.nil : AngleTree) (b :: p) = none := by
  simp only [treeAfter, List.foldl_cons, Option.bind_some, treeChild]
  rw [List.foldl_fixed' (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]

/-- Genuine downward visits to valid addresses are strictly ordered by
the left-first lexicographic order on those addresses. -/
theorem contourEntryIndex_lt_of_physicalAddressLex (T : AngleTree) {p q : List Bool}
    (h : PhysicalAddressLex p q) (hp : (treeAfter T p).isSome) (hq : (treeAfter T q).isSome) :
    contourEntryIndex T p < contourEntryIndex T q := by
  induction h generalizing T with
  | @nil b q =>
    cases T with
    | nil => simp [treeAfter_nil_cons_entry_order] at hq
    | node a L R =>
      cases b <;> simp only [contourEntryIndex] <;> omega
  | @rel b p c q h =>
    obtain ⟨rfl, rfl⟩ := h
    cases T with
    | nil => simp [treeAfter_nil_cons_entry_order] at hp
    | node a L R =>
      have hLeft : (treeAfter L p).isSome := hp
      have hI := (List.getElem?_eq_some_iff.mp
        (contourEdgeVisits_getElem?_entryIndex L p hLeft)).1
      simp only [contourEntryIndex]
      omega
  | @cons b p q h ih =>
    cases T with
    | nil => simp [treeAfter_nil_cons_entry_order] at hp
    | node a L R =>
      cases b
      · have hI := ih L hp hq
        simp only [contourEntryIndex]
        omega
      · have hI := ih R hp hq
        simp only [contourEntryIndex]
        omega

namespace OrdinaryOffspring

private theorem leafNodeAddress_lex_append_of_lt (s : Shape) (p q : LeafNodeIndex s)
    (a b : List Bool) (h : (leafNodeOrder s p).val < (leafNodeOrder s q).val) :
    PhysicalAddressLex (nodeAddress s (embedLeafNode s p) ++ a)
      (nodeAddress s (embedLeafNode s q) ++ b) := by
  induction s with
  | nil =>
    cases p
    cases q
    exact (Nat.lt_irrefl _ h).elim
  | node u L R ihL ihR =>
    cases u
    rcases p with p | p <;> rcases q with q | q
    · apply List.Lex.cons
      exact ihL p q h
    · exact List.Lex.rel ⟨rfl, rfl⟩
    · change L.numLeaves + (leafNodeOrder R p).val < (leafNodeOrder L q).val at h
      have hq := (leafNodeOrder L q).isLt
      omega
    · apply List.Lex.cons
      apply ihR p q
      change L.numLeaves + (leafNodeOrder R p).val <
        L.numLeaves + (leafNodeOrder R q).val at h
      omega

private theorem blackOrder_pairwise_leafNodeOrder (p : OrdinaryRootTag) :
    (ordinaryRootBlackOrder p).Pairwise (fun a b =>
      (leafNodeOrder p.1 a.val).val < (leafNodeOrder p.1 b.val).val) := by
  classical
  unfold ordinaryRootBlackOrder
  rw [List.pairwise_filterMap, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij a ha b hb
  have hSlot (k : Fin p.1.numLeaves) (c : OrdinaryRootBlackSlot p.1 p.2)
      (hc : (if h : p.2 ≠ some ((leafNodeOrder p.1).symm k) then
          some ⟨(leafNodeOrder p.1).symm k, h⟩ else none) = some c) :
      leafNodeOrder p.1 c.val = k := by
    by_cases h : p.2 ≠ some ((leafNodeOrder p.1).symm k)
    · rw [dite_eq_left h] at hc
      rw [← Option.some.inj hc, Equiv.apply_symm_apply]
    · rw [dite_eq_right h] at hc
      contradiction
  rw [hSlot _ _ ha, hSlot _ _ hb]
  simpa only [List.getElem_finRange, Fin.val_cast] using hij

private def orderClockChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j, h.1⟩, h.2.1⟩

/-- Original ordinary preorder addresses are strictly left-first
lexicographic when read as complete addresses in the physical tree. -/
theorem actualOrdinaryPreorderPortPaths_pairwise_physicalAddressLex (t : OrdinaryExplorationTree) :
    (actualOrdinaryPreorderPortPaths t).Pairwise
      (fun a b => PhysicalAddressLex a.flatten b.flatten) := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let slots := ordinaryRootBlackOrder r.1
    let child := orderClockChild t
    let paths := fun (j : OrdinaryRootBlackSlot r.1.1 r.1.2) =>
      (actualOrdinaryPreorderPortPaths (child j)).map
        (List.cons (ordinaryRootBlackChildAddress r j))
    rw [actualOrdinaryPreorderPortPaths]
    change ([] :: slots.flatMap paths).Pairwise (fun a b => PhysicalAddressLex a.flatten b.flatten)
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hb
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hj
      rw [List.flatten_nil, List.flatten_cons]
      have hne := actual_ordinary_child_physical_address_nonempty t j
      cases h : ordinaryRootBlackChildAddress r j with
      | nil => exact (hne h).elim
      | cons b w => exact List.Lex.nil
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro j _
        have hsize : size.rel (child j) t := (ordinaryRootReadout_child_strict_and_size t j).2.2
        apply (ih (child j) hsize).map
        intro p q h
        change PhysicalAddressLex p.flatten q.flatten at h
        change PhysicalAddressLex ((ordinaryRootBlackChildAddress r j) ++ p.flatten)
          ((ordinaryRootBlackChildAddress r j) ++ q.flatten)
        induction ordinaryRootBlackChildAddress r j with
        | nil => exact h
        | cons a p ihp => exact List.Lex.cons ihp
      · apply (blackOrder_pairwise_leafNodeOrder r.1).imp
        intro j k h x hx y hy
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
        exact leafNodeAddress_lex_append_of_lt _ j.val k.val p.flatten q.flatten h

private theorem treeAfter_isSome_of_down_visit (t : FiniteTree) (a : List Bool)
    (j : Fin (finiteContourEdgeVisits t).length) (hj : (finiteContourEdgeVisits t).get j = (a, true)) :
    (treeAfter (decode t.1 t.2) a).isSome := by
  let T := decode t.1 t.2
  have hQ : (a, true) ∈ contourEdgeVisits T := hj ▸ List.get_mem _ j
  have h : (a, true) ∈ (contourEdgeVisits T).filter
      (fun q : List Bool × Bool => decide (q.1 = a)) :=
    List.mem_filter.mpr ⟨hQ, by simp⟩
  rw [contourEdgeVisits_filter_address] at h
  by_contra hn
  simp [T, hn] at h

open scoped unitInterval in
/-- All actual ordinary entries at successive preorder indices occur at
strictly increasing positions in the original finite binary contour. -/
theorem actualOrdinaryMarkedWordReadout_physical_entry_order (t : OrdinaryExplorationTree)
    (i k : ℕ) (hik : i < k) (hk : k < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ (p q : List (List Bool)) (a b : Fin (finiteContourEdgeVisits t.val.val).length),
      (actualOrdinaryPreorderPortPaths t)[i]? = some p ∧
      (actualOrdinaryPreorderPortPaths t)[k]? = some q ∧
      (finiteContourEdgeVisits t.val.val).get a = (p.flatten, true) ∧
      (finiteContourEdgeVisits t.val.val).get b = (q.flatten, true) ∧ a < b := by
  obtain ⟨p, hp, _, a, _, _, ha, _⟩ :=
    actualOrdinaryMarkedWordReadout_physical_entry_height t i (hik.trans hk)
  obtain ⟨q, hq, _, b, _, _, hb, _⟩ :=
    actualOrdinaryMarkedWordReadout_physical_entry_height t k hk
  refine ⟨p, q, a, b, hp, hq, ha, hb, ?_⟩
  obtain ⟨hi', hiEq⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hk', hkEq⟩ := List.getElem?_eq_some_iff.mp hq
  have hLex := List.Pairwise.rel_getElem_of_lt hi' hk'
    (actualOrdinaryPreorderPortPaths_pairwise_physicalAddressLex t) hik
  rw [hiEq, hkEq] at hLex
  let T := decode t.val.val.1 t.val.val.2
  have hpa := treeAfter_isSome_of_down_visit t.val.val p.flatten a ha
  have hqb := treeAfter_isSome_of_down_visit t.val.val q.flatten b hb
  change a.val < b.val
  rw [contourEdgeVisits_entryIndex_eq_of_get T _ a ha,
    contourEdgeVisits_entryIndex_eq_of_get T _ b hb]
  exact contourEntryIndex_lt_of_physicalAddressLex T hLex hpa hqb

end OrdinaryOffspring
end WP.V5.Brownian.BC
