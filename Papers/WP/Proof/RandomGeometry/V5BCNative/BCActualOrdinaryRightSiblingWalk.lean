import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPreorderHeight

/-! The original arity walk is the number of as yet unvisited right
siblings along the true ordinary ancestry at each original preorder vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private def rightSiblingPairs {α : Type*} : List α → List (α × ℕ)
  | [] => []
  | j :: rest => (j,rest.length) :: rightSiblingPairs rest

private theorem rightSiblingPairs_length {α : Type*} (P : List α) :
    (rightSiblingPairs P).length = P.length := by
  induction P with
  | nil => rfl
  | cons j rest ih => simp [rightSiblingPairs,ih]

private theorem rightSiblingPairs_get {α : Type*} (P : List α) (i : ℕ) (hi : i < P.length) :
    (rightSiblingPairs P)[i]'(by rwa [rightSiblingPairs_length]) = (P[i],P.length - (i + 1)) := by
  induction P generalizing i with
  | nil => simp at hi
  | cons j rest ih =>
    cases i with
    | zero => simp [rightSiblingPairs]
    | succ i =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      simpa [rightSiblingPairs,Nat.succ_sub_succ_eq_sub] using ih i hi'

/-- The count of actual later black siblings across this original
ordered outgoing black port. -/
def ordinaryRootRightSiblingCount (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) : ℕ :=
  (ordinaryRootBlackOrder p).length - ((ordinaryRootBlackOrderEquiv p).symm j).val - 1

private theorem rightSiblingPairs_weight {p : OrdinaryRootTag}
    {j : OrdinaryRootBlackSlot p.1 p.2} {k : ℕ}
    (hk : (j, k) ∈ rightSiblingPairs (ordinaryRootBlackOrder p)) :
    k = ordinaryRootRightSiblingCount p j := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hk
  have hI : i.val < (ordinaryRootBlackOrder p).length := by
    simpa only [rightSiblingPairs_length] using i.isLt
  have h := rightSiblingPairs_get (ordinaryRootBlackOrder p) i.val hI
  change (rightSiblingPairs (ordinaryRootBlackOrder p))[i.val] = (j,k) at hi
  rw [hi] at h
  let k' : Fin (ordinaryRootBlackOrder p).length := ⟨i.val,hI⟩
  have hJ : ordinaryRootBlackOrderEquiv p k' = j := by
    rw [ordinaryRootBlackOrderEquiv_apply]
    exact (congrArg Prod.fst h).symm
  have hI' : (ordinaryRootBlackOrderEquiv p).symm j = k' := by rw [← hJ,Equiv.symm_apply_apply]
  have hK := congrArg Prod.snd h
  rw [ordinaryRootRightSiblingCount,hI']
  change k = (ordinaryRootBlackOrder p).length - i.val - 1
  change k = (ordinaryRootBlackOrder p).length - (i.val + 1) at hK
  omega

private def rightSiblingChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem rightSiblingChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (rightSiblingChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

/-- The true right-sibling counts of every original ordinary ancestry
path, listed in their original ordinary arity preorder. -/
def actualOrdinaryRightSiblingPaths (t : OrdinaryExplorationTree) : List (List ℕ) :=
  let r := ordinaryRootReadout t.val.val
  [] :: (rightSiblingPairs (ordinaryRootBlackOrder r.1)).flatMap fun jk =>
    (actualOrdinaryRightSiblingPaths (rightSiblingChild t jk.1)).map (List.cons jk.2)
termination_by t.val.val.1.numLeaves
decreasing_by exact rightSiblingChild_size t jk.1

/-- A nonempty original ancestry path begins at the corresponding true
black slot and contributes exactly its original later-child count. -/
theorem actualOrdinaryRightSiblingPaths_cons (t : OrdinaryExplorationTree)
    (a : ℕ) (p : List ℕ) (hp : a :: p ∈ actualOrdinaryRightSiblingPaths t) :
    let r := ordinaryRootReadout t.val.val
    ∃ (j : OrdinaryRootBlackSlot r.1.1 r.1.2) (u : OrdinaryExplorationTree),
      u.val.val = r.2.2 j ∧ a = ordinaryRootRightSiblingCount r.1 j ∧
      p ∈ actualOrdinaryRightSiblingPaths u := by
  rw [actualOrdinaryRightSiblingPaths] at hp
  have hm := (List.mem_cons.mp hp).resolve_left (List.cons_ne_nil a p)
  obtain ⟨⟨j,k⟩,hj,hRest⟩ := List.mem_flatMap.mp hm
  obtain ⟨q,hq,hEq⟩ := List.mem_map.mp hRest
  obtain ⟨hK,hQ⟩ := List.cons.inj hEq
  exact ⟨j,rightSiblingChild t j,rfl,hK.symm.trans (rightSiblingPairs_weight hj),hQ ▸ hq⟩

private theorem ordinaryArityWalkAt_skip_word (w u : List ℕ)
    (hw : ReadsOffspringWord 1 w 0) (i : ℕ) :
    ordinaryArityWalkAt (w ++ u) (w.length + i) = ordinaryArityWalkAt u i - 1 := by
  have ht := hw.total
  have hsum : offspringIncrementSum w = -1 := by omega
  unfold ordinaryArityWalkAt
  rw [List.take_append,List.take_of_length_le (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  simp only [offspringIncrementSum,List.map_append,List.sum_append]
  unfold offspringIncrementSum at hsum
  omega

private theorem ordinaryArityWalkAt_with_tail (w u : List ℕ) (i : ℕ) (hi : i ≤ w.length) :
    ordinaryArityWalkAt (w ++ u) i = ordinaryArityWalkAt w i := by
  simp only [ordinaryArityWalkAt,List.take_append_of_le_length hi]

private theorem rightSibling_forest_read {α : Type*} (P : List α)
    (word : α → List ℕ) (path : α → List (List ℕ))
    (hRead : ∀ j, ReadsOffspringWord 1 (word j) 0)
    (hChild : ∀ j, (path j).length = (word j).length ∧
      ∀ i < (word j).length, ∃ q, (path j)[i]? = some q ∧
        (q.sum : ℤ) = ordinaryArityWalkAt (word j) i) :
    let paths := (rightSiblingPairs P).flatMap fun jk => (path jk.1).map (List.cons jk.2)
    let words := P.flatMap word
    paths.length = words.length ∧
      ∀ i < words.length, ∃ q, paths[i]? = some q ∧
        (q.sum : ℤ) + 1 = (P.length : ℤ) + ordinaryArityWalkAt words i := by
  induction P with
  | nil => simp [rightSiblingPairs]
  | cons j rest ih =>
    obtain ⟨hLen,hStep⟩ := hChild j
    let tailPaths := (rightSiblingPairs rest).flatMap fun jk => (path jk.1).map (List.cons jk.2)
    let tailWords := rest.flatMap word
    obtain ⟨hTailLen,hTailStep⟩ := ih
    change tailPaths.length = tailWords.length at hTailLen
    change ((path j).map (List.cons rest.length) ++ tailPaths).length =
      (word j ++ tailWords).length ∧ _
    refine ⟨by simp only [List.length_append,List.length_map,hLen,hTailLen],?_⟩
    intro i hi
    change i < (word j ++ tailWords).length at hi
    change ∃ q, ((path j).map (List.cons rest.length) ++ tailPaths)[i]? = some q ∧ _
    by_cases hFirst : i < (word j).length
    · have hP : i < ((path j).map (List.cons rest.length)).length := by rwa [List.length_map,hLen]
      obtain ⟨q,hq,hSum⟩ := hStep i hFirst
      refine ⟨rest.length :: q,?_,?_⟩
      · rw [List.getElem?_append_left hP,List.getElem?_map,hq,Option.map_some]
      · rw [List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_succ,List.flatMap_cons,
          ordinaryArityWalkAt_with_tail _ _ _ hFirst.le,hSum]
        omega
    · let m := i - (word j).length
      have hI : i = (word j).length + m := by dsimp [m]; omega
      have hm : m < tailWords.length := by rw [List.length_append,hI] at hi; omega
      obtain ⟨q,hq,hSum⟩ := hTailStep m hm
      have hP : ((path j).map (List.cons rest.length)).length ≤ i := by
        rw [List.length_map,hLen]; omega
      refine ⟨q,?_,?_⟩
      · rw [List.getElem?_append_right hP,List.length_map,hLen,hI,Nat.add_sub_cancel_left]
        exact hq
      · rw [hI,List.flatMap_cons,ordinaryArityWalkAt_skip_word _ _ (hRead j),
          List.length_cons,Nat.cast_succ]
        omega

/-- At every original ordinary arity preorder vertex, its actual walk
value is exactly the sum of its unvisited later-child counts. -/
theorem actualOrdinaryRightSiblingPaths_walk (t : OrdinaryExplorationTree) :
    (actualOrdinaryRightSiblingPaths t).length = (ordinaryDegreeWordReadout t.val.val).length ∧
    ∀ i < (ordinaryDegreeWordReadout t.val.val).length,
      ∃ q, (actualOrdinaryRightSiblingPaths t)[i]? = some q ∧
        (q.sum : ℤ) = ordinaryArityWalkAt (ordinaryDegreeWordReadout t.val.val) i := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let P := ordinaryRootBlackOrder r.1
    let word j := ordinaryDegreeWordReadout (rightSiblingChild t j).val.val
    let paths j := actualOrdinaryRightSiblingPaths (rightSiblingChild t j)
    have hW : ordinaryDegreeWordReadout t.val.val = P.length :: P.flatMap word :=
      ordinaryDegreeWordReadout_eq_throughRoot t
    have hP : actualOrdinaryRightSiblingPaths t = [] ::
        (rightSiblingPairs P).flatMap (fun jk => (paths jk.1).map (List.cons jk.2)) := by
      rw [actualOrdinaryRightSiblingPaths]
    have hRead (j : OrdinaryRootBlackSlot r.1.1 r.1.2) : ReadsOffspringWord 1 (word j) 0 := by
      dsimp [word]
      rw [ordinaryDegreeWordReadout_eq_actual]
      exact actualOrdinaryLexicographicDegreeWord_read (rightSiblingChild t j)
    have hProps := rightSibling_forest_read P word paths hRead
      (fun j => ih _ (rightSiblingChild_size t j))
    rw [hP,hW]
    refine ⟨by simp only [List.length_cons,hProps.1],?_⟩
    intro i hi
    cases i with
    | zero => exact ⟨[],rfl,rfl⟩
    | succ i =>
      have hi' : i < (P.flatMap word).length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨q,hq,hSum⟩ := hProps.2 i hi'
      refine ⟨q,hq,?_⟩
      simp only [ordinaryArityWalkAt,List.take_succ_cons,offspringIncrementSum,List.map_cons,
        List.sum_cons] at hSum ⊢
      omega

private theorem rightSibling_forest_map_length {α : Type*} (P : List α)
    (paths : α → List (List ℕ)) :
    ((rightSiblingPairs P).flatMap fun jk => (paths jk.1).map (List.cons jk.2)).map List.length =
      (P.flatMap fun j => (paths j).map List.length).map Nat.succ := by
  induction P with
  | nil => rfl
  | cons j rest ih =>
    simp only [rightSiblingPairs,List.flatMap_cons,List.map_append,List.map_map]
    rw [ih]
    rfl

/-- Each list of right-sibling counts has exactly one entry for each
actual ordinary ancestor, in the same true preorder. -/
theorem actualOrdinaryRightSiblingPaths_map_length (t : OrdinaryExplorationTree) :
    (actualOrdinaryRightSiblingPaths t).map List.length = actualOrdinaryPreorderDepthWord t := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let P := ordinaryRootBlackOrder r.1
    let paths j := actualOrdinaryRightSiblingPaths (rightSiblingChild t j)
    rw [actualOrdinaryRightSiblingPaths,actualOrdinaryPreorderDepthWord,List.map_cons]
    change 0 :: ((rightSiblingPairs P).flatMap fun jk =>
      (paths jk.1).map (List.cons jk.2)).map List.length =
        0 :: (P.flatMap fun j =>
          actualOrdinaryPreorderDepthWord (rightSiblingChild t j)).map Nat.succ
    rw [rightSibling_forest_map_length]
    have h : (fun j => (paths j).map List.length) =
        fun j => actualOrdinaryPreorderDepthWord (rightSiblingChild t j) := by
      funext j
      exact ih _ (rightSiblingChild_size t j)
    rw [h]

/-- The literal marked-word walk value and the literal ladder depth at
the same vertex read the sum and length of the same actual ancestry path. -/
theorem actualOrdinaryMarkedWordReadout_rightSibling_walk_depth (t : OrdinaryExplorationTree)
    (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ q, (actualOrdinaryRightSiblingPaths t)[i]? = some q ∧
      (q.sum : ℤ) = ordinaryArityWalkAt ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i ∧
      q.length =
        ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i := by
  have hLen := hi
  rw [← List.length_map (f := Prod.fst),ordinaryMarkedWordReadout_map_fst] at hLen
  obtain ⟨q,hq,hWalk⟩ := (actualOrdinaryRightSiblingPaths_walk t).2 i hLen
  have hDepth := actualOrdinaryMarkedWordReadout_preorder_height t i hi
  rw [← actualOrdinaryRightSiblingPaths_map_length,List.getElem?_map,hq,Option.map_some,
    Option.some.injEq] at hDepth
  exact ⟨q,hq,by simpa only [ordinaryMarkedWordReadout_map_fst] using hWalk,hDepth⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
