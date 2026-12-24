import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitOrder

/-! A complete visit of an actual contour branch contains every visit in
its subtree, in the original directed order. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common FirstCut HeadBlob CyclicReroot WP.V5.Brownian.BC.Geometry

private def prefixVisit (p : List Bool) (visit : List Bool × Bool) : List Bool × Bool :=
  (p ++ visit.1, visit.2)

private theorem avoids_prefix_of_other_child {b b' : Bool} (h : b ≠ b')
    (p : List Bool) (q : List Bool × Bool) :
    ¬ ∃ r, (prefixVisit [b'] q).1 = (b :: p) ++ r := by
  rintro ⟨r,he⟩
  exact h (List.cons.inj he).1.symm

private theorem avoids_prefixed_visit {b : Bool} {p : List Bool} {q : List Bool × Bool}
    (h : ¬ ∃ r, q.1 = p ++ r) :
    ¬ ∃ r, (prefixVisit [b] q).1 = (b :: p) ++ r := by
  rintro ⟨r,he⟩
  exact h ⟨r,(List.cons.inj he).2⟩

/-- All and only visits in the subtree at a valid address are a single
contiguous block of the original traversal. -/
theorem contourEdgeVisits_subtree_block {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) :
    ∃ before after : List (List Bool × Bool),
      contourEdgeVisits T = before ++ (contourEdgeVisits U).map (prefixVisit p) ++ after ∧
      ∀ q ∈ before ++ after, ¬ ∃ r, q.1 = p ++ r := by
  induction p generalizing T with
  | nil =>
    have hTU : T = U := by simpa only [treeAfter, List.foldl_nil, Option.some.injEq] using h
    subst U
    have hId : prefixVisit [] = id := by
      funext q
      cases q
      rfl
    exact ⟨[],[],by simp [hId],by simp⟩
  | cons b p ih =>
    cases T with
    | nil =>
      have hx : treeAfter (.nil : AngleTree) (b :: p) = none := by
        simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild]
        rw [List.foldl_fixed' (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]
      rw [hx] at h
      contradiction
    | node a L R =>
      cases b
      · have hChild : treeAfter L p = some U := h
        obtain ⟨before,after,hBlock,hOutside⟩ := ih hChild
        refine ⟨[([],true)] ++ before.map (prefixVisit [false]),
          after.map (prefixVisit [false]) ++ (contourEdgeVisits R).map (prefixVisit [true]) ++
            [([],false)],?_,?_⟩
        · simp only [contourEdgeVisits,hBlock,List.map_append,List.map_map,List.append_assoc]
          rfl
        · intro q hq
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hq
          rcases hq with (rfl | ⟨w,hw,rfl⟩) | ((⟨w,hw,rfl⟩ | ⟨w,_,rfl⟩) | rfl)
          · simp
          · exact avoids_prefixed_visit (hOutside w (List.mem_append_left _ hw))
          · exact avoids_prefixed_visit (hOutside w (List.mem_append_right _ hw))
          · exact avoids_prefix_of_other_child (by decide) p w
          · simp
      · have hChild : treeAfter R p = some U := h
        obtain ⟨before,after,hBlock,hOutside⟩ := ih hChild
        refine ⟨[([],true)] ++ (contourEdgeVisits L).map (prefixVisit [false]) ++
          before.map (prefixVisit [true]), after.map (prefixVisit [true]) ++ [([],false)],?_,?_⟩
        · simp only [contourEdgeVisits,hBlock,List.map_append,List.map_map,List.append_assoc]
          rfl
        · intro q hq
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hq
          rcases hq with ((rfl | ⟨w,_,rfl⟩) | ⟨w,hw,rfl⟩) | (⟨w,hw,rfl⟩ | rfl)
          · simp
          · exact avoids_prefix_of_other_child (by decide) p w
          · exact avoids_prefixed_visit (hOutside w (List.mem_append_left _ hw))
          · exact avoids_prefixed_visit (hOutside w (List.mem_append_right _ hw))
          · simp

/-- Each directed visit of the original tree has one index. -/
theorem contourEdgeVisits_nodup (T : AngleTree) : (contourEdgeVisits T).Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  rintro ⟨p,b⟩
  rw [←List.count_filter (p := fun q : List Bool × Bool => decide (q.1 = p)) (by simp),
    contourEdgeVisits_filter_address]
  cases (treeAfter T p).isSome <;> cases b <;> simp

private theorem contour_root_visit_endpoints (T : AngleTree) :
    ∃ other : List (List Bool × Bool),
      contourEdgeVisits T = [([],true)] ++ other ++ [([],false)] := by
  cases T with
  | nil => exact ⟨[],rfl⟩
  | node ab L R =>
    exact ⟨(contourEdgeVisits L).map (prefixVisit [false]) ++
      (contourEdgeVisits R).map (prefixVisit [true]),by rw [contourEdgeVisits]; simp only [List.append_assoc]; rfl⟩

private theorem idxOf_after_prefix {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hN : l.Nodup) {before after : List α} {q : α}
    (h : l = before ++ q :: after) :
    l.idxOf q = before.length := by
  have hGet : l[before.length]? = some q := by
    rw [h,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hGet
  simpa only [he] using hN.idxOf_getElem before.length hi

/-- The exact index window of an original contour subtree starts at its
entering visit and ends at its returning visit, inclusive. -/
theorem contourEdgeVisits_subtree_indices {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) {k : ℕ} {q : List Bool × Bool}
    (hAt : (contourEdgeVisits T)[k]? = some q) :
    (contourEdgeVisits T).idxOf (p,true) ≤ k ∧ k ≤ (contourEdgeVisits T).idxOf (p,false)
      ↔ p <+: q.1 := by
  obtain ⟨before,after,hBlock,hOutside⟩ := contourEdgeVisits_subtree_block h
  obtain ⟨other,hMiddle⟩ := contour_root_visit_endpoints U
  let B := (contourEdgeVisits U).map (prefixVisit p)
  let C := other.map (prefixVisit p)
  let l := contourEdgeVisits T
  have hN : l.Nodup := contourEdgeVisits_nodup T
  have hFmt : B = [(p,true)] ++ C ++ [(p,false)] := by
    simp only [B,hMiddle,List.map_append,List.map_cons,List.map_nil,prefixVisit,List.append_nil,C]
  have hL : l = before ++ B ++ after := hBlock
  have hStart : l.idxOf (p,true) = before.length := by
    apply idxOf_after_prefix hN (after:=C ++ [(p,false)] ++ after)
    simp only [hL,hFmt,List.append_assoc,List.cons_append,List.nil_append]
  have hEnd : l.idxOf (p,false) + 1 = before.length + B.length := by
    have he : l.idxOf (p,false) = (before ++ [(p,true)] ++ C).length := by
      apply idxOf_after_prefix hN (before:=before ++ [(p,true)] ++ C) (after:=after)
      simp only [hL,hFmt,List.append_assoc,List.cons_append,List.nil_append]
    rw [he,hFmt]
    simp only [List.length_append,List.length_singleton]
    omega
  have hBB : before.length ≤ k ∧ k < (before ++ B).length ↔
      l.idxOf (p,true) ≤ k ∧ k ≤ l.idxOf (p,false) := by
    rw [hStart,List.length_append]
    omega
  change (l.idxOf (p,true) ≤ k ∧ k ≤ l.idxOf (p,false)) ↔ p <+: q.1
  rw [←hBB]
  constructor
  · rintro ⟨hLk,hRk⟩
    change l[k]? = some q at hAt
    rw [hL,List.getElem?_append_left hRk,List.getElem?_append_right hLk] at hAt
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hAt
    have hMem : q ∈ B := he ▸ List.getElem_mem hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hMem
    exact ⟨w.1,rfl⟩
  · rintro ⟨r,hr⟩
    have hPrefix : ∃ s, q.1 = p ++ s := ⟨r,hr.symm⟩
    constructor
    · by_contra! hLt
      change l[k]? = some q at hAt
      rw [hL,List.getElem?_append_left (lt_of_lt_of_le hLt (by simp)),
        List.getElem?_append_left hLt] at hAt
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hAt
      exact hOutside q (List.mem_append_left _ (he ▸ List.getElem_mem hi)) hPrefix
    · by_contra! hGe
      change l[k]? = some q at hAt
      rw [hL,List.getElem?_append_right hGe] at hAt
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hAt
      exact hOutside q (List.mem_append_right _ (he ▸ List.getElem_mem hi)) hPrefix

end WP.V5.Brownian.BC
