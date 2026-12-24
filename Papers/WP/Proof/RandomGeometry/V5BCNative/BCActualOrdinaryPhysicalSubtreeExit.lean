import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalExitClock

/-! At entry and exit, the true binary contour subtree and the complete
marked ordinary preorder subword describe the same original subtree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem flatMap_aligned_position {J A B : Type*} (spots : List J)
    (f : J → List A) (g : J → List B) (hLen : ∀ j ∈ spots, (f j).length = (g j).length)
    (i : ℕ) (a : A) (ha : (spots.flatMap f)[i]? = some a) :
    ∃ (before : List J) (j : J) (after : List J) (k : ℕ),
      spots = before ++ j :: after ∧ (f j)[k]? = some a ∧
      i = (before.flatMap g).length + k := by
  induction spots generalizing i with
  | nil => simp at ha
  | cons j spots ih =>
    have hJ := hLen j List.mem_cons_self
    rw [List.flatMap_cons] at ha
    by_cases hi : i < (f j).length
    · rw [List.getElem?_append_left hi] at ha
      exact ⟨[], j, spots, i, rfl, ha, (Nat.zero_add i).symm⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at ha
      obtain ⟨before, k, after, n, hs, hk, hTake⟩ :=
        ih (fun j hj => hLen j (List.mem_cons_of_mem _ hj)) _ ha
      refine ⟨j :: before, k, after, n, by rw [List.cons_append, ← hs], hk, ?_⟩
      rw [List.flatMap_cons, List.length_append]
      omega

private def exitClockChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j, h.1⟩, h.2.1⟩

private theorem actualOrdinaryPreorderPortPaths_length_eq_word_exit (t : OrdinaryExplorationTree) :
    (actualOrdinaryPreorderPortPaths t).length =
      (ordinaryMarkedWordReadout t.val.val).length := by
  have h := congrArg List.length (actualOrdinaryPreorderPortPaths_map_length t)
  rw [List.length_map, (actualOrdinaryPreorderDepthWord_ladder t).1,
    ← ordinaryMarkedWordReadout_map_fst, List.length_map] at h
  exact h

/-- Starting at a genuine original ordinary vertex, the entire original
marked word of its physical descendant subtree occurs as a contiguous
block of the complete marked preorder word. -/
theorem actualOrdinaryPreorderPortPaths_subtree_marked_block (t : OrdinaryExplorationTree)
    (i : ℕ) (p : List (List Bool)) (hp : (actualOrdinaryPreorderPortPaths t)[i]? = some p) :
    ∃ (u : OrdinaryExplorationTree) (before after : List (ℕ × ℕ)),
      treeAfter (decode t.val.val.1 t.val.val.2) p.flatten =
        some (decode u.val.val.1 u.val.val.2) ∧
      before.length = i ∧
      ordinaryMarkedWordReadout t.val.val =
        before ++ ordinaryMarkedWordReadout u.val.val ++ after := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing i p with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    rw [actualOrdinaryPreorderPortPaths] at hp
    cases i with
    | zero =>
      have he : [] = p := Option.some.inj hp
      subst p
      exact ⟨t, [], [], rfl, rfl, by simp⟩
    | succ i =>
      let spots := ordinaryRootBlackOrder r.1
      let f := fun (j : OrdinaryRootBlackSlot r.1.1 r.1.2) =>
        (actualOrdinaryPreorderPortPaths (exitClockChild t j)).map
          (List.cons (ordinaryRootBlackChildAddress r j))
      let g := fun (j : OrdinaryRootBlackSlot r.1.1 r.1.2) =>
        ordinaryMarkedWordReadout (r.2.2 j)
      change (spots.flatMap f)[i]? = some p at hp
      have hLen (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
          (f j).length = (g j).length := by
        simp only [f, List.length_map, actualOrdinaryPreorderPortPaths_length_eq_word_exit]
        rfl
      obtain ⟨left, j, right, n, hSplit, hGet, hIndex⟩ :=
        flatMap_aligned_position spots f g (fun j _ => hLen j) i p hp
      let child := exitClockChild t j
      let addr := ordinaryRootBlackChildAddress r j
      change ((actualOrdinaryPreorderPortPaths child).map (List.cons addr))[n]? =
        some p at hGet
      rw [List.getElem?_map] at hGet
      cases hChild : (actualOrdinaryPreorderPortPaths child)[n]? with
      | none => simp [hChild] at hGet
      | some q =>
        rw [hChild, Option.map_some, Option.some.injEq] at hGet
        subst p
        have hsmall : size.rel child t := (ordinaryRootReadout_child_strict_and_size t j).2.2
        obtain ⟨u, before, after, hAt, hb, hWord⟩ := ih child hsmall n q hChild
        refine ⟨u, ordinaryRootDegreeMark r.1 :: left.flatMap g ++ before,
          after ++ right.flatMap g, ?_, ?_, ?_⟩
        · rw [List.flatten_cons, ordinary_physical_treeAfter_append
            (actual_ordinary_child_at_physical_address t.val j)]
          exact hAt
        · simp only [List.length_append, List.length_cons, hb]
          omega
        · rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
          change ordinaryRootDegreeMark r.1 :: spots.flatMap g = _
          rw [hSplit, List.flatMap_append, List.flatMap_cons]
          change ordinaryRootDegreeMark r.1 ::
            (left.flatMap g ++ (ordinaryMarkedWordReadout child.val.val ++ right.flatMap g)) = _
          simp only [hWord, List.cons_append, List.append_assoc]

private theorem offspringIncrementSum_append_exit (u v : List ℕ) :
    offspringIncrementSum (u ++ v) = offspringIncrementSum u + offspringIncrementSum v := by
  simp only [offspringIncrementSum, List.map_append, List.sum_append]

private theorem ordinaryMarkedPrefix_take_append_boundary (before block after : List (ℕ × ℕ)) :
    (before ++ block ++ after).take before.length = before ∧
      (before ++ block ++ after).take (before.length + block.length) = before ++ block := by
  constructor
  · rw [List.append_assoc, List.take_append_length]
  · rw [← List.length_append, List.take_append_length]

/-- The Lukasiewicz walk on the full original marked tree loses exactly
one unit at the end of the actual marked subtree block. -/
theorem ordinaryArityWalkAt_marked_subtree_end
    (t u : OrdinaryExplorationTree) (before after : List (ℕ × ℕ))
    (h : ordinaryMarkedWordReadout t.val.val =
      before ++ ordinaryMarkedWordReadout u.val.val ++ after) :
    ordinaryArityWalkAt ((ordinaryMarkedWordReadout t.val.val).map Prod.fst)
        (before.length + (ordinaryMarkedWordReadout u.val.val).length) =
      ordinaryArityWalkAt ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) before.length - 1 := by
  have hRead : ReadsOffspringWord 1 ((ordinaryMarkedWordReadout u.val.val).map Prod.fst) 0 := by
    rw [ordinaryMarkedWordReadout_map_fst, ordinaryDegreeWordReadout_eq_actual]
    exact actualOrdinaryLexicographicDegreeWord_read u
  have hTotal := hRead.total
  have hBlock := ordinaryMarkedPrefix_take_append_boundary before
    (ordinaryMarkedWordReadout u.val.val) after
  unfold ordinaryArityWalkAt
  rw [← List.map_take, ← List.map_take, h, hBlock.1, hBlock.2, List.map_append,
    offspringIncrementSum_append_exit]
  omega

/-- A complete genuine ordinary subtree has exactly its original number
of physical leaves in the corresponding completed marked word block. -/
theorem ordinaryMarkedRedPrefix_sum_subtree_end
    (t u : OrdinaryExplorationTree) (before after : List (ℕ × ℕ))
    (h : ordinaryMarkedWordReadout t.val.val =
      before ++ ordinaryMarkedWordReadout u.val.val ++ after) :
    ((((ordinaryMarkedWordReadout t.val.val).take
          (before.length + (ordinaryMarkedWordReadout u.val.val).length)).map Prod.snd).sum) =
      ((((ordinaryMarkedWordReadout t.val.val).take before.length).map Prod.snd).sum) +
        u.val.val.1.numLeaves := by
  have hBlock := ordinaryMarkedPrefix_take_append_boundary before
    (ordinaryMarkedWordReadout u.val.val) after
  rw [h, hBlock.1, hBlock.2, List.map_append, List.sum_append, ordinaryMarkedWordReadout_red_sum]

/-- At the same ordinary vertex, the exact original physical exit
matches the completed marked preorder block, including its one-unit
Lukasiewicz decrement and its ending red prefix. -/
theorem actualOrdinaryMarkedWordReadout_physical_exit_near_red_prefix
    (t : OrdinaryExplorationTree) (i : ℕ) (p : List (List Bool))
    (hp : (actualOrdinaryPreorderPortPaths t)[i]? = some p) :
    ∃ (u : OrdinaryExplorationTree) (k : ℕ),
      treeAfter (decode t.val.val.1 t.val.val.2) p.flatten =
        some (decode u.val.val.1 u.val.val.2) ∧
      k = i + (ordinaryMarkedWordReadout u.val.val).length ∧
      i < k ∧ k ≤ (ordinaryMarkedWordReadout t.val.val).length ∧
      ordinaryArityWalkAt ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) k =
        ordinaryArityWalkAt ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i - 1 ∧
      ∃ (j : Fin (finiteContourEdgeVisits t.val.val).length) (s : I),
        j.val = contourExitIndex (decode t.val.val.1 t.val.val.2) p.flatten ∧
        (s : ℝ) = ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t.val.val).length ∧
        (finiteContourEdgeVisits t.val.val).get j = (p.flatten, false) ∧
        finiteContourHeightPath t.val.val s = (p.flatten.length : ℝ) ∧
        |(s : ℝ) - ((((ordinaryMarkedWordReadout t.val.val).take k).map Prod.snd).sum : ℝ) /
            t.val.val.1.numLeaves| ≤
          ((p.flatten.length : ℝ) + 2) / (finiteContourEdgeVisits t.val.val).length +
            (p.length : ℝ) / t.val.val.1.numLeaves := by
  obtain ⟨u, before, after, hRoot, hBefore, hBlock⟩ :=
    actualOrdinaryPreorderPortPaths_subtree_marked_block t i p hp
  let w := ordinaryMarkedWordReadout t.val.val
  let v := ordinaryMarkedWordReadout u.val.val
  let k := i + v.length
  have hv : 0 < v.length := by
    dsimp [v]
    rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
    simp
  have hk : k ≤ w.length := by
    change k ≤ (ordinaryMarkedWordReadout t.val.val).length
    rw [hBlock, List.length_append, List.length_append]
    dsimp [k, v]
    omega
  have hWalk := ordinaryArityWalkAt_marked_subtree_end t u before after hBlock
  rw [hBefore] at hWalk
  refine ⟨u, k, hRoot, rfl, by dsimp [k]; omega, hk, hWalk, ?_⟩
  obtain ⟨j, s, hJ, hs, hGet, hHeight⟩ := actualPhysicalHeight_at_subtree_exit t.val.val hRoot
  refine ⟨j, s, hJ, hs, hGet, hHeight, ?_⟩
  have hT := contourExitIndex_time_near_completed_leaf_proportion hRoot
  have hSize (a : FiniteTree) : (decode a.1 a.2).numLeaves = a.1.numLeaves := by
    rw [FirstCut.native_decode_legacy, WP.V5.BC.decode_numLeaves]
  change |((contourExitIndex (decode t.val.val.1 t.val.val.2) p.flatten : ℝ) + 1) /
        (finiteContourEdgeVisits t.val.val).length -
      ((contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) p.flatten +
        (decode u.val.val.1 u.val.val.2).numLeaves : ℕ) : ℝ) /
        (decode t.val.val.1 t.val.val.2).numLeaves| ≤
      ((p.flatten.length : ℝ) + 2) / (finiteContourEdgeVisits t.val.val).length at hT
  rw [← hJ, ← hs, hSize u.val.val, hSize t.val.val] at hT
  let A := contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) p.flatten
  let B := ((w.take i).map Prod.snd).sum
  let L := u.val.val.1.numLeaves
  let N := t.val.val.1.numLeaves
  let M := ((w.take k).map Prod.snd).sum
  have hB := ordinaryMarkedRedPrefix_sum_subtree_end t u before after hBlock
  rw [hBefore] at hB
  change M = B + L at hB
  obtain ⟨hAB, hBA⟩ := actualOrdinaryPreorderPortPaths_leaf_prefix_bounds t i p hp
  change A ≤ B at hAB
  change B ≤ A + p.length at hBA
  have hAexit : A + L ≤ M := by omega
  have hBexit : M ≤ (A + L) + p.length := by omega
  have hAexit' : ((A + L : ℕ) : ℝ) ≤ M := by exact_mod_cast hAexit
  have hBexit' : (M : ℝ) ≤ ((A + L : ℕ) : ℝ) + p.length := by exact_mod_cast hBexit
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (BinaryTree.numLeaves_pos _)
  have hRatio : |((A + L : ℕ) : ℝ) / N - (M : ℝ) / N| ≤ (p.length : ℝ) / N := by
    rw [← sub_div, abs_div, abs_of_pos hN, abs_of_nonpos (sub_nonpos.mpr hAexit')]
    exact div_le_div_of_nonneg_right (by linarith only [hBexit']) hN.le
  exact (abs_sub_le (s : ℝ) (((A + L : ℕ) : ℝ) / N) ((M : ℝ) / N)).trans
    (add_le_add hT hRatio)

end WP.V5.Brownian.BC.OrdinaryOffspring
