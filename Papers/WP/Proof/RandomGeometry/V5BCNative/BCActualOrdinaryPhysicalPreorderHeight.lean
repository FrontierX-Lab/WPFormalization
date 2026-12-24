import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalChildAddress
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight

/-! The original ordinary preorder reads the exact black-edge addresses.
The true binary DFS height at a blob root sums their actual physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open Set

private def ordinaryPhysicalPreorderChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem ordinaryPhysicalPreorderChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (ordinaryPhysicalPreorderChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

/-- Keep every true in-parent physical address along each actual ordinary
ancestral path, in exactly the original black-port preorder. -/
def actualOrdinaryPreorderPortPaths (t : OrdinaryExplorationTree) : List (List (List Bool)) :=
  let r := ordinaryRootReadout t.val.val
  [] :: (ordinaryRootBlackOrder r.1).flatMap fun j =>
    (actualOrdinaryPreorderPortPaths (ordinaryPhysicalPreorderChild t j)).map
      (List.cons (ordinaryRootBlackChildAddress r j))
termination_by t.val.val.1.numLeaves
decreasing_by exact ordinaryPhysicalPreorderChild_size t j

/-- Counting the true physical edge blocks gives the native ordinary depth
word, on the original physical preorder and before any limiting operation. -/
theorem actualOrdinaryPreorderPortPaths_map_length (t : OrdinaryExplorationTree) :
    (actualOrdinaryPreorderPortPaths t).map List.length = actualOrdinaryPreorderDepthWord t := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let P := ordinaryRootBlackOrder r.1
    let child := ordinaryPhysicalPreorderChild t
    have hRec (j : OrdinaryRootBlackSlot r.1.1 r.1.2) := ih (child j)
      (ordinaryPhysicalPreorderChild_size t j)
    rw [actualOrdinaryPreorderPortPaths,actualOrdinaryPreorderDepthWord]
    change (List.cons ([] : List (List Bool)) (P.flatMap fun j =>
      (actualOrdinaryPreorderPortPaths (child j)).map
        (List.cons (ordinaryRootBlackChildAddress r j)))).map List.length =
      0 :: (P.flatMap fun j => actualOrdinaryPreorderDepthWord (child j)).map Nat.succ
    simp only [List.map_cons,List.length_nil,List.map_flatMap,List.map_map]
    congr 1
    congr 1
    funext j
    rw [← hRec j,List.map_map]
    rfl

private theorem actualOrdinaryPreorderPortPaths_physical (t : OrdinaryExplorationTree)
    (p : List (List Bool)) (hp : p ∈ actualOrdinaryPreorderPortPaths t) :
    ∃ U : AngleTree, treeAfter (decode t.val.val.1 t.val.val.2) p.flatten = some U := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing p with
  | h t ih =>
    rw [actualOrdinaryPreorderPortPaths] at hp
    obtain hp | hp := List.mem_cons.mp hp
    · subst p
      exact ⟨_,rfl⟩
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      obtain ⟨U,hU⟩ := ih (ordinaryPhysicalPreorderChild t j)
        (ordinaryPhysicalPreorderChild_size t j) q hq
      refine ⟨U,?_⟩
      rw [List.flatten_cons,ordinary_physical_treeAfter_append
        (actual_ordinary_child_at_physical_address t.val j)]
      exact hU

private theorem actualPhysicalHeight_at_valid_contour_entry (t : FiniteTree) (p : List Bool)
    (h : (treeAfter (decode t.1 t.2) p).isSome) :
    ∃ (i : Fin (finiteContourEdgeVisits t).length) (s : I),
      (s : ℝ) = ((i.val : ℝ) + 1) / (finiteContourEdgeVisits t).length ∧
      (finiteContourEdgeVisits t).get i = (p,true) ∧
      finiteContourHeightPath t s = (p.length : ℝ) + 1 := by
  let D := (finiteContourEdgeVisits t).length
  have hm : (p,true) ∈ finiteContourEdgeVisits t := by
    have hf : (p,true) ∈
        (contourEdgeVisits (decode t.1 t.2)).filter (fun q => decide (q.1 = p)) := by
      rw [contourEdgeVisits_filter_address]
      simp [h]
    exact (List.mem_filter.mp hf).1
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let s : I := ⟨((i.val : ℝ) + 1) / D,by
    refine ⟨by positivity,(div_le_one hD).mpr ?_⟩
    exact_mod_cast Nat.succ_le_of_lt i.isLt⟩
  refine ⟨i,s,rfl,hi,?_⟩
  have hHeight := contourHeightAt_step (decode t.1 t.2) i (θ := 1) ⟨zero_le_one,le_rfl⟩
  dsimp only at hHeight
  change (contourEdgeVisits (decode t.1 t.2)).get i = (p,true) at hi
  rw [hi] at hHeight
  change contourHeightAt (decode t.1 t.2) ((D : ℝ) * (((i.val : ℝ) + 1) / D)) = _
  rw [mul_comm,div_mul_cancel₀ _ hD.ne']
  exact hHeight

/-- At every native marked-arity pre-order vertex, the ladder-record count
counts its true ordinary ancestors, and the binary DFS value at its exact
entry time is the sum of the original physical lengths plus the root edge. -/
theorem actualOrdinaryMarkedWordReadout_physical_entry_height (t : OrdinaryExplorationTree)
    (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ p : List (List Bool), (actualOrdinaryPreorderPortPaths t)[i]? = some p ∧
      p.length = ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i ∧
      ∃ (j : Fin (finiteContourEdgeVisits t.val.val).length) (s : I),
        (s : ℝ) = ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t.val.val).length ∧
        (finiteContourEdgeVisits t.val.val).get j = (p.flatten,true) ∧
        finiteContourHeightPath t.val.val s = (p.flatten.length : ℝ) + 1 := by
  have hMap := actualOrdinaryPreorderPortPaths_map_length t
  have hDepth := actualOrdinaryMarkedWordReadout_preorder_height t i hi
  rw [← hMap,List.getElem?_map] at hDepth
  cases hp : (actualOrdinaryPreorderPortPaths t)[i]? with
  | none => simp [hp] at hDepth
  | some p =>
    rw [hp,Option.map_some,Option.some.injEq] at hDepth
    have hpMem := List.mem_iff_getElem?.mpr ⟨i,hp⟩
    obtain ⟨V,hV⟩ := actualOrdinaryPreorderPortPaths_physical t p hpMem
    refine ⟨p,rfl,hDepth,?_⟩
    exact actualPhysicalHeight_at_valid_contour_entry t.val.val p.flatten (by rw [hV]; trivial)

private theorem actualOrdinaryPreorderPortPaths_cover_physical_address (t : OrdinaryExplorationTree)
    (q : List Bool) (hq : (treeAfter (decode t.val.val.1 t.val.val.2) q).isSome) :
    ∃ (p : List (List Bool)) (u : OrdinaryExplorationTree)
      (v : NodeIndex (ordinaryRootReadout u.val.val).1.1),
      p ∈ actualOrdinaryPreorderPortPaths t ∧
      treeAfter (decode t.val.val.1 t.val.val.2) p.flatten = some (decode u.val.val.1 u.val.val.2) ∧
      q = p.flatten ++ nodeAddress (ordinaryRootReadout u.val.val).1.1 v := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing q with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    rcases actual_ordinary_physical_address_root_or_child t.val q hq with hRoot | hChild
    · obtain ⟨v,hv⟩ := hRoot
      refine ⟨[],t,v,?_,rfl,hv.symm⟩
      rw [actualOrdinaryPreorderPortPaths]
      exact List.mem_cons_self
    · obtain ⟨j,w,hw,hwValid⟩ := hChild
      let child := ordinaryPhysicalPreorderChild t j
      obtain ⟨p,u,v,hp,hAt,hv⟩ := ih child (ordinaryPhysicalPreorderChild_size t j) w hwValid
      let addr := ordinaryRootBlackChildAddress r j
      refine ⟨addr :: p,u,v,?_,?_,?_⟩
      · rw [actualOrdinaryPreorderPortPaths]
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨j,mem_ordinaryRootBlackOrder _ j,
          List.mem_map.mpr ⟨p,hp,rfl⟩⟩
      · rw [List.flatten_cons,ordinary_physical_treeAfter_append
          (actual_ordinary_child_at_physical_address t.val j)]
        exact hAt
      · rw [hw,hv,List.flatten_cons,List.append_assoc]

private theorem ordinary_physical_visit_address_valid (t : FiniteTree)
    (i : Fin (finiteContourEdgeVisits t).length) :
    (treeAfter (decode t.1 t.2) ((finiteContourEdgeVisits t).get i).1).isSome := by
  let T := decode t.1 t.2
  let q := (finiteContourEdgeVisits t).get i
  have hMem : q ∈ (contourEdgeVisits T).filter (fun r => decide (r.1 = q.1)) := by
    apply List.mem_filter.mpr
    exact ⟨List.getElem_mem i.isLt,by simp⟩
  rw [contourEdgeVisits_filter_address] at hMem
  by_contra! h
  change ¬ (treeAfter T q.1).isSome at h
  simp [h] at hMem

/-- Every physical visit, including the inside of any original blob,
reads the original ancestor path and its exact remaining within-blob
address. This applies at both directions and all phases of the true DFS. -/
theorem actual_ordinary_full_physical_contour_height (t : OrdinaryExplorationTree)
    (i : Fin (finiteContourEdgeVisits t.val.val).length) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    let q := (finiteContourEdgeVisits t.val.val).get i
    let T := decode t.val.val.1 t.val.val.2
    ∃ (j : ℕ) (p : List (List Bool)) (u : OrdinaryExplorationTree)
      (v : NodeIndex (ordinaryRootReadout u.val.val).1.1),
        j < (ordinaryMarkedWordReadout t.val.val).length ∧
        (actualOrdinaryPreorderPortPaths t)[j]? = some p ∧
        p.length = ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) j ∧
        treeAfter T p.flatten = some (decode u.val.val.1 u.val.val.2) ∧
        q.1 = p.flatten ++ nodeAddress (ordinaryRootReadout u.val.val).1.1 v ∧
        contourHeightAt T ((i.val : ℝ) + θ) = (p.flatten.length : ℝ) +
          ((nodeAddress (ordinaryRootReadout u.val.val).1.1 v).length : ℝ) +
            if q.2 then θ else 1 - θ := by
  intro q T
  obtain ⟨p,u,v,hp,hU,hq⟩ := actualOrdinaryPreorderPortPaths_cover_physical_address t q.1
    (ordinary_physical_visit_address_valid t.val.val i)
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
  have hJ : j < (actualOrdinaryPreorderPortPaths t).length := (List.getElem?_eq_some_iff.mp hj).1
  have hLen := congrArg List.length (actualOrdinaryPreorderPortPaths_map_length t)
  rw [List.length_map,(actualOrdinaryPreorderDepthWord_ladder t).1,
    ← ordinaryMarkedWordReadout_map_fst,List.length_map] at hLen
  have hj' : j < (ordinaryMarkedWordReadout t.val.val).length := hLen ▸ hJ
  have hRec := actualOrdinaryMarkedWordReadout_preorder_height t j hj'
  rw [← actualOrdinaryPreorderPortPaths_map_length,List.getElem?_map,hj,Option.map_some,
    Option.some.injEq] at hRec
  refine ⟨j,p,u,v,hj',hj,hRec,hU,hq,?_⟩
  have hh := contourHeightAt_step T i hθ
  change contourHeightAt T ((i.val : ℝ) + θ) = (q.1.length : ℝ) +
    if q.2 then θ else 1 - θ at hh
  rw [hh,hq,List.length_append,Nat.cast_add]

end WP.V5.Brownian.BC.OrdinaryOffspring
