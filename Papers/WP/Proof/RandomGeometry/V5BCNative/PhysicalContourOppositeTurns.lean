import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder

/-! The actual folded and cubic turns of the opposite labelled visits. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private def prefixVisitAddress (p : List Bool) (q : List Bool × Bool) : List Bool × Bool :=
  (p++q.1,q.2)

/-- The exact right-first visits of a genuine subtree are a single
contiguous block in the original opposite walk, with literal labels. -/
theorem contourOppositeVisits_subtree_block {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) :
    ∃ before after : List (List Bool × Bool),
      contourOppositeVisits T = before ++ (contourOppositeVisits U).map (prefixVisitAddress p) ++ after := by
  induction p generalizing T with
  | nil =>
    have hTU : T = U := by simpa only [treeAfter,List.foldl_nil,Option.some.injEq] using h
    subst U
    have hId : prefixVisitAddress [] = id := by funext q; cases q; rfl
    exact ⟨[],[],by simp [hId]⟩
  | cons b p ih =>
    cases T with
    | nil =>
      have hx : treeAfter (.nil : AngleTree) (b :: p) = none := by
        simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild]
        rw [List.foldl_fixed' (fun c => (rfl : (none : Option AngleTree).bind (treeChild c) = none))]
      rw [hx] at h
      contradiction
    | node a L R =>
      cases b
      · have hChild : treeAfter L p = some U := h
        obtain ⟨before, after, hBlock⟩ := ih hChild
        refine ⟨[([],true)] ++ (contourOppositeVisits R).map (prefixVisitAddress [true]) ++
          before.map (prefixVisitAddress [false]), after.map (prefixVisitAddress [false]) ++
            [([],false)],?_⟩
        simp only [contourOppositeVisits,hBlock,List.map_append,List.map_map,List.append_assoc]
        rfl
      · have hChild : treeAfter R p = some U := h
        obtain ⟨before,after,hBlock⟩ := ih hChild
        refine ⟨[([],true)] ++ before.map (prefixVisitAddress [true]),
          after.map (prefixVisitAddress [true]) ++ (contourOppositeVisits L).map (prefixVisitAddress [false]) ++
            [([],false)],?_⟩
        simp only [contourOppositeVisits,hBlock,List.map_append,List.map_map,List.append_assoc]
        rfl

private theorem contour_opposite_root_visits (T : AngleTree) :
    ∃ middle : List (List Bool × Bool),
      contourOppositeVisits T = [([],true)] ++ middle ++ [([],false)] := by
  cases T with
  | nil => exact ⟨[],rfl⟩
  | node ab L R =>
    exact ⟨(contourOppositeVisits R).map (prefixVisitAddress [true]) ++
      (contourOppositeVisits L).map (prefixVisitAddress [false]),
      by rw [contourOppositeVisits]; simp only [List.append_assoc]; rfl⟩

/-- The two actual directions on the folded incoming edge are
consecutive at the original leaf address. -/
theorem contourOppositeVisits_leaf_turn {T : AngleTree} {p : List Bool}
    (h : treeAfter T p = some .nil) : [(p,true),(p,false)] <:+: contourOppositeVisits T := by
  obtain ⟨before,after,hBlock⟩ := contourOppositeVisits_subtree_block h
  exact ⟨before,after,by rw [hBlock]; simp [contourOppositeVisits,prefixVisitAddress]⟩

/-- At each actual cubic label the right-first original contour has its
three exact turn pairs. The side order is incoming, right, left and back
to incoming, corresponding to side indices `0, 2, 1, 0`. -/
theorem contourOppositeVisits_cubic_turns {T L R : AngleTree} {p : List Bool} {ab : ℝ × ℝ}
    (h : treeAfter T p = some (.node ab L R)) :
    [(p,true),(p++[true],true)] <:+: contourOppositeVisits T ∧
    [(p++[true],false),(p++[false],true)] <:+: contourOppositeVisits T ∧
    [(p++[false],false),(p,false)] <:+: contourOppositeVisits T := by
  obtain ⟨before,after,hBlock⟩ := contourOppositeVisits_subtree_block h
  obtain ⟨rm,hr⟩ := contour_opposite_root_visits R
  obtain ⟨lm,hl⟩ := contour_opposite_root_visits L
  let r := rm.map (prefixVisitAddress (p++[true]))
  let l := lm.map (prefixVisitAddress (p++[false]))
  have hmap (b : Bool) (vs : List (List Bool × Bool)) :
      vs.map (fun q => (p ++ b :: q.1,q.2)) = vs.map (prefixVisitAddress (p++[b])) := by
    apply congrArg (fun f => vs.map f)
    funext q
    simp [prefixVisitAddress,List.append_assoc]
  have hSeq : contourOppositeVisits T = before ++ [(p,true),(p++[true],true)] ++ r ++
      [(p++[true],false),(p++[false],true)] ++ l ++ [(p++[false],false),(p,false)] ++ after := by
    rw [hBlock,contourOppositeVisits,hr,hl]
    simp only [r,l,List.map_append,List.map_cons,List.map_nil,List.map_map,List.append_assoc,Function.comp_def,
      prefixVisitAddress,List.append_nil,List.cons_append,List.nil_append]
    rw [hmap true rm,hmap false lm]
  refine ⟨⟨before,r++[(p++[true],false),(p++[false],true)]++l++[(p++[false],false),(p,false)]++after,?_⟩,
    ⟨before++[(p,true),(p++[true],true)]++r,l++[(p++[false],false),(p,false)]++after,?_⟩,
    ⟨before++[(p,true),(p++[true],true)]++r++[(p++[true],false),(p++[false],true)]++l,after,?_⟩⟩ <;>
      rw [hSeq] <;> simp only [List.append_assoc]

end WP.V5.Brownian.BC
