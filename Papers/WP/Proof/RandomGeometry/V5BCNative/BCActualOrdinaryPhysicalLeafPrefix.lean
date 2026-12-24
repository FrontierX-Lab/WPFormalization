import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalEntryClock

/-! The original contour leaf prefix splits into the complete preceding
grafted subtrees and the physical leaf prefix within the selected subtree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry

theorem contourLeafPrefixCount_append {T U : AngleTree} {p : List Bool}
    (hp : treeAfter T p = some U) (q : List Bool) :
    contourLeafPrefixCount T (p ++ q) =
      contourLeafPrefixCount T p + contourLeafPrefixCount U q := by
  induction p generalizing T with
  | nil =>
    have h : T = U := Option.some.inj hp
    subst U
    cases T <;> simp only [List.nil_append, contourLeafPrefixCount, Nat.zero_add]
  | cons b p ih =>
    cases T with
    | nil =>
      have hNone : treeAfter (.nil : AngleTree) (b :: p) = none := by
        simp only [treeAfter, List.foldl_cons, Option.bind_some, treeChild]
        rw [List.foldl_fixed'
          (fun b => (rfl : (none : Option AngleTree).bind (treeChild b) = none))]
      rw [hNone] at hp
      contradiction
    | node a L R =>
      cases b
      · exact ih (T := L) hp
      · change L.numLeaves + contourLeafPrefixCount R (p ++ q) =
          (L.numLeaves + contourLeafPrefixCount R p) + contourLeafPrefixCount U q
        rw [ih (T := R) hp, Nat.add_assoc]

namespace OrdinaryOffspring

open VertexRoot

/-- The literal planar root leaves, in the same order used by black slot readout. -/
def ordinaryPlanarRootLeaves (s : Shape) : List (LeafNodeIndex s) :=
  List.ofFn (leafNodeOrder s).symm

private theorem ordinaryPlanarRootLeaves_node (l r : Shape) :
    ordinaryPlanarRootLeaves (.node () l r) =
      (ordinaryPlanarRootLeaves l).map Sum.inl ++ (ordinaryPlanarRootLeaves r).map Sum.inr := by
  unfold ordinaryPlanarRootLeaves
  change @List.ofFn (LeafNodeIndex l ⊕ LeafNodeIndex r) (l.numLeaves + r.numLeaves)
    (leafNodeOrder (.node () l r)).symm = _
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  congr 1
  · congr 1
    funext i
    apply (leafNodeOrder (.node () l r)).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    change i.val = (leafNodeOrder l ((leafNodeOrder l).symm i)).val
    rw [Equiv.apply_symm_apply]
  · congr 1
    funext i
    apply (leafNodeOrder (.node () l r)).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    change l.numLeaves + i.val = l.numLeaves + (leafNodeOrder r ((leafNodeOrder r).symm i)).val
    rw [Equiv.apply_symm_apply]

private theorem sum_ordinaryPlanarRootLeaves (s : Shape) (f : LeafNodeIndex s → ℕ) :
    ((ordinaryPlanarRootLeaves s).map f).sum = ∑ i, f i := by
  rw [ordinaryPlanarRootLeaves, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp (leafNodeOrder s).symm f

/-- The physical leaf count to the left of a literal graft port is the
sum of sizes of exactly the earlier whole grafts. -/
theorem contourLeafPrefixCount_at_graft_leaf (s : Shape) (children : LeafNodeIndex s → Shape)
    (x : Coordinates (graftLeafShapes s children)) (j : LeafNodeIndex s) :
    contourLeafPrefixCount (decode (graftLeafShapes s children) x)
      (nodeAddress s (embedLeafNode s j)) =
      (((ordinaryPlanarRootLeaves s).take (leafNodeOrder s j).val).map
        (fun k => (children k).numLeaves)).sum := by
  induction s with
  | nil =>
    cases j
    change contourLeafPrefixCount (decode (children ()) x) [] = 0
    cases decode (children ()) x <;> rfl
  | node u l r ihL ihR =>
    cases u
    change LeafNodeIndex l ⊕ LeafNodeIndex r → Shape at children
    rw [ordinaryPlanarRootLeaves_node]
    let L := graftLeafShapes l (fun k => children (Sum.inl k))
    let R := graftLeafShapes r (fun k => children (Sum.inr k))
    change Coordinates (.node () L R) at x
    change contourLeafPrefixCount (decode (.node () L R) x)
      (nodeAddress (.node () l r) (embedLeafNode (.node () l r) j)) = _
    cases j with
    | inl j =>
      change LeafNodeIndex l at j
      have hLen : (leafNodeOrder l j).val ≤ ((ordinaryPlanarRootLeaves l).map
          (@Sum.inl (LeafNodeIndex l) (LeafNodeIndex r))).length := by
        simp only [List.length_map, ordinaryPlanarRootLeaves, List.length_ofFn]
        exact (leafNodeOrder l j).isLt.le
      change contourLeafPrefixCount (decode L (leftCoordinates L R x))
        (nodeAddress l (embedLeafNode l j)) =
        ((((_ : List (LeafNodeIndex l ⊕ LeafNodeIndex r)) ++ _).take (leafNodeOrder l j).val).map
          (fun k => (children k).numLeaves)).sum
      rw [List.take_append_of_le_length hLen, ← List.map_take, List.map_map]
      exact ihL _ _ j
    | inr j =>
      change LeafNodeIndex r at j
      have hLen : ((ordinaryPlanarRootLeaves l).map
          (@Sum.inl (LeafNodeIndex l) (LeafNodeIndex r))).length = l.numLeaves := by
        simp only [List.length_map, ordinaryPlanarRootLeaves, List.length_ofFn]
      change (decode L (leftCoordinates L R x)).numLeaves +
        contourLeafPrefixCount (decode R (rightCoordinates L R x))
          (nodeAddress r (embedLeafNode r j)) =
        ((((_ : List (LeafNodeIndex l ⊕ LeafNodeIndex r)) ++ _).take
          (l.numLeaves + (leafNodeOrder r j).val)).map (fun k => (children k).numLeaves)).sum
      rw [← hLen, List.take_length_add_append, List.map_append, List.sum_append,
        ← List.map_take, List.map_map, List.map_map, ihR _ _ j]
      rw [FirstCut.native_decode_legacy, WP.V5.BC.decode_numLeaves, graftLeafShapes_numLeaves,
        sum_ordinaryPlanarRootLeaves]
      rfl

private theorem ordinaryPlanarRootLeaves_nodup (s : Shape) :
    (ordinaryPlanarRootLeaves s).Nodup := by
  rw [ordinaryPlanarRootLeaves, List.ofFn_eq_map]
  exact (List.nodup_finRange _).map (leafNodeOrder s).symm.injective

open Classical in
private def keepBlackRootSlot (p : OrdinaryRootTag) (j : LeafNodeIndex p.1) :
    Option (OrdinaryRootBlackSlot p.1 p.2) :=
  if h : p.2 ≠ some j then some ⟨j, h⟩ else none

private theorem ordinaryRootBlackOrder_eq_filterMap_planarRootLeaves (p : OrdinaryRootTag) :
    ordinaryRootBlackOrder p =
      (ordinaryPlanarRootLeaves p.1).filterMap (keepBlackRootSlot p) := by
  rw [ordinaryPlanarRootLeaves, List.ofFn_eq_map]
  rfl

private theorem ordinaryPlanarRootLeaves_split (p : OrdinaryRootTag) (j : LeafNodeIndex p.1) :
    let l := ordinaryPlanarRootLeaves p.1
    let i := (leafNodeOrder p.1 j).val
    l = l.take i ++ j :: l.drop (i + 1) := by
  intro l i
  have hi : i < l.length := by
    simpa only [l, ordinaryPlanarRootLeaves, List.length_ofFn] using (leafNodeOrder p.1 j).isLt
  have hj : l[i] = j := by
    simp [l, i, ordinaryPlanarRootLeaves]
  conv_lhs => rw [← List.take_append_drop (i + 1) l, List.take_succ_eq_append_getElem hi, hj]
  simp

private theorem graftLeafWeights_eq_blackWeights_of_all_black (p : OrdinaryRootTag)
    (w : LeafNodeIndex p.1 → ℕ) (l : List (LeafNodeIndex p.1))
    (hBlack : ∀ j ∈ l, p.2 ≠ some j) :
    (l.map w).sum = ((l.filterMap (keepBlackRootSlot p)).map fun j => w j.val).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := hBlack j List.mem_cons_self
    have hKeep : keepBlackRootSlot p j = some ⟨j, hj⟩ := dite_eq_left hj
    simp only [List.map_cons, List.filterMap_cons, hKeep, List.sum_cons]
    rw [ih fun k hk => hBlack k (List.mem_cons_of_mem _ hk)]

private theorem graftLeafWeights_bounds_blackWeights (p : OrdinaryRootTag)
    (w : LeafNodeIndex p.1 → ℕ) (hRed : ∀ j, p.2 = some j → w j = 1)
    (l : List (LeafNodeIndex p.1)) (hNodup : l.Nodup) :
    let b := ((l.filterMap (keepBlackRootSlot p)).map fun j => w j.val).sum
    b ≤ (l.map w).sum ∧ (l.map w).sum ≤ b + redBit (ordinaryRootTagPatch p) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hn := List.nodup_cons.mp hNodup
    by_cases hj : p.2 = some j
    · have hBlack (k : LeafNodeIndex p.1) (hk : k ∈ l) : p.2 ≠ some k := by
        intro h
        have hEq := Option.some.inj (hj.symm.trans h)
        exact hn.1 (hEq ▸ hk)
      have hW := graftLeafWeights_eq_blackWeights_of_all_black p w l hBlack
      have hBit : redBit (ordinaryRootTagPatch p) = 1 := by
        simp [redBit, ordinaryRootTagPatch, hj]
      have hKeep : keepBlackRootSlot p j = none := dite_eq_right (fun h => h hj)
      simp only [List.filterMap_cons, hKeep, List.map_cons, List.sum_cons, hRed j hj, hBit]
      omega
    · have h := ih hn.2
      have hKeep : keepBlackRootSlot p j = some ⟨j, hj⟩ := dite_eq_left hj
      simp only [List.filterMap_cons, hKeep, List.map_cons, List.sum_cons]
      exact ⟨by omega, by omega⟩

/-- The physical prefix at an actual ordinary child port comprises the
preceding complete black children and at most the root's genuine red leaf. -/
theorem actual_ordinary_child_leaf_prefix_bounds (t : StrictFiniteTree (Real.pi / 2)) :
    let r := ordinaryRootReadout t.val
    ∀ (j : OrdinaryRootBlackSlot r.1.1 r.1.2)
      (before after : List (OrdinaryRootBlackSlot r.1.1 r.1.2)),
      ordinaryRootBlackOrder r.1 = before ++ j :: after →
      let b := (before.map fun k => (r.2.2 k).1.numLeaves).sum
      let a := contourLeafPrefixCount (decode t.val.1 t.val.2)
        (ordinaryRootBlackChildAddress r j)
      b ≤ a ∧ a ≤ b + (ordinaryRootDegreeMark r.1).2 := by
  obtain ⟨⟨s, x⟩, hStrict⟩ := t
  obtain ⟨⟨g, hGraft⟩, hFibre⟩ := actualOrdinaryFiniteGraftFibre_cover s x hStrict
  change graftLeafShapes g.skeleton g.children = s at hGraft
  subst s
  dsimp only
  have hRead : ordinaryRootReadout ⟨graftLeafShapes g.skeleton g.children, x⟩ =
      ordinaryRootReadoutAt (graftLeafShapes g.skeleton g.children) ⟨g, rfl⟩ x :=
    ordinaryRootReadout_eq_on_fibre _ ⟨g, rfl⟩ x hFibre
  rw [hRead]
  let p : OrdinaryRootTag := ⟨g.skeleton, g.red⟩
  intro j before after hSplit
  change OrdinaryRootBlackSlot p.1 p.2 at j
  change List (OrdinaryRootBlackSlot p.1 p.2) at before after
  change ordinaryRootBlackOrder p = before ++ j :: after at hSplit
  let l := (ordinaryPlanarRootLeaves p.1).take (leafNodeOrder p.1 j.val).val
  let k := (ordinaryPlanarRootLeaves p.1).drop ((leafNodeOrder p.1 j.val).val + 1)
  have hPlanar := ordinaryPlanarRootLeaves_split p j.val
  change ordinaryPlanarRootLeaves p.1 = l ++ j.val :: k at hPlanar
  have hList : ordinaryRootBlackOrder p =
      l.filterMap (keepBlackRootSlot p) ++ j :: k.filterMap (keepBlackRootSlot p) := by
    rw [ordinaryRootBlackOrder_eq_filterMap_planarRootLeaves, hPlanar, List.filterMap_append]
    have hj : keepBlackRootSlot p j.val = some j := dite_eq_left j.property
    simp only [List.filterMap_cons, hj]
  have hND := ordinaryRootBlackOrder_nodup p
  rw [hSplit, List.nodup_append, List.nodup_cons] at hND
  have hb : j ∉ before := by
    intro hm
    exact hND.2.2 j hm j List.mem_cons_self rfl
  have hBefore : l.filterMap (keepBlackRootSlot p) = before :=
    ((List.append_cons_inj_of_notMem hb hND.2.1.1).mp (hSplit.symm.trans hList)).1.symm
  have hl : l.Nodup := by
    have h := ordinaryPlanarRootLeaves_nodup p.1
    rw [hPlanar, List.nodup_append] at h
    exact h.1
  change ((before.map fun k => (g.children k.val).numLeaves).sum ≤
      contourLeafPrefixCount (decode (graftLeafShapes g.skeleton g.children) x)
        (nodeAddress g.skeleton (embedLeafNode g.skeleton j.val))) ∧
    (contourLeafPrefixCount (decode (graftLeafShapes g.skeleton g.children) x)
        (nodeAddress g.skeleton (embedLeafNode g.skeleton j.val)) ≤
      (before.map fun k => (g.children k.val).numLeaves).sum + redBit (ordinaryRootTagPatch p))
  rw [contourLeafPrefixCount_at_graft_leaf]
  have hOne (q : LeafNodeIndex p.1) (hq : p.2 = some q) : (g.children q).numLeaves = 1 := by
    rw [g.redNil q hq]
    rfl
  have hBound := graftLeafWeights_bounds_blackWeights p (fun q => (g.children q).numLeaves)
    hOne l hl
  dsimp only at hBound
  simpa only [hBefore,l] using hBound

private theorem take_flatMap_of_aligned_get {J A B : Type*} (slots : List J)
    (f : J → List A) (g : J → List B) (hLen : ∀ j ∈ slots, (f j).length = (g j).length)
    (i : ℕ) (a : A) (ha : (slots.flatMap f)[i]? = some a) :
    ∃ (before : List J) (j : J) (after : List J) (k : ℕ),
      slots = before ++ j :: after ∧ (f j)[k]? = some a ∧
      (slots.flatMap g).take i = before.flatMap g ++ (g j).take k := by
  induction slots generalizing i with
  | nil => simp at ha
  | cons j slots ih =>
    have hJ := hLen j List.mem_cons_self
    rw [List.flatMap_cons] at ha
    by_cases hi : i < (f j).length
    · rw [List.getElem?_append_left hi] at ha
      refine ⟨[], j, slots, i, rfl, ha, ?_⟩
      simpa only [List.flatMap_cons, List.flatMap_nil, List.nil_append]
        using List.take_append_of_le_length (l₂ := slots.flatMap g) (show i ≤ (g j).length by omega)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at ha
      obtain ⟨before, k, after, n, hs, hk, hTake⟩ :=
        ih (fun j hj => hLen j (List.mem_cons_of_mem _ hj)) _ ha
      refine ⟨j :: before, k, after, n, by rw [List.cons_append, ← hs], hk, ?_⟩
      have hi' : i = (g j).length + (i - (f j).length) := by omega
      rw [hi', List.flatMap_cons, List.take_length_add_append, hTake,
        List.flatMap_cons, List.append_assoc]

private def ordinaryClockChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j, h.1⟩, h.2.1⟩

private theorem ordinaryClockChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (ordinaryClockChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

private theorem actualOrdinaryPreorderPortPaths_length_eq_markedWord (t : OrdinaryExplorationTree) :
    (actualOrdinaryPreorderPortPaths t).length =
      (ordinaryMarkedWordReadout t.val.val).length := by
  have h := congrArg List.length (actualOrdinaryPreorderPortPaths_map_length t)
  rw [List.length_map, (actualOrdinaryPreorderDepthWord_ladder t).1,
    ← ordinaryMarkedWordReadout_map_fst, List.length_map] at h
  exact h

private theorem sum_redMarks_flatMap_clock {J : Type*} (l : List J) (w : J → List (ℕ × ℕ)) :
    ((l.flatMap w).map Prod.snd).sum = (l.map fun j => ((w j).map Prod.snd).sum).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

/-- At an ordinary preorder entry, the only red marks in the preorder
prefix which can still be to the right in the physical order belong to
ordinary ancestors. Thus the discrepancy is one-sided and at most the
ordinary depth. -/
theorem actualOrdinaryPreorderPortPaths_leaf_prefix_bounds (t : OrdinaryExplorationTree)
    (i : ℕ) (p : List (List Bool)) (hp : (actualOrdinaryPreorderPortPaths t)[i]? = some p) :
    let a := contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) p.flatten
    let b := (((ordinaryMarkedWordReadout t.val.val).take i).map Prod.snd).sum
    a ≤ b ∧ b ≤ a + p.length := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing i p with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    rw [actualOrdinaryPreorderPortPaths] at hp
    dsimp only
    rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
    cases i with
    | zero =>
      have he : [] = p := Option.some.inj hp
      subst p
      simp only [List.flatten_nil, List.take_zero, List.map_nil, List.sum_nil, List.length_nil]
      cases decode t.val.val.1 t.val.val.2 <;> simp [contourLeafPrefixCount]
    | succ i =>
      let ord := ordinaryRootBlackOrder r.1
      let f := fun (j : OrdinaryRootBlackSlot r.1.1 r.1.2) =>
        (actualOrdinaryPreorderPortPaths (ordinaryClockChild t j)).map
          (List.cons (ordinaryRootBlackChildAddress r j))
      let g := fun (j : OrdinaryRootBlackSlot r.1.1 r.1.2) =>
        ordinaryMarkedWordReadout (r.2.2 j)
      change (ord.flatMap f)[i]? = some p at hp
      have hLen (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :
          (f j).length = (g j).length := by
        simp only [f, List.length_map, actualOrdinaryPreorderPortPaths_length_eq_markedWord]
        rfl
      obtain ⟨before, j, after, n, hSplit, hGet, hTake⟩ :=
        take_flatMap_of_aligned_get ord f g (fun j _ => hLen j) i p hp
      let child := ordinaryClockChild t j
      let addr := ordinaryRootBlackChildAddress r j
      change ((actualOrdinaryPreorderPortPaths child).map (List.cons addr))[n]? = some p at hGet
      rw [List.getElem?_map] at hGet
      cases hChild : (actualOrdinaryPreorderPortPaths child)[n]? with
      | none => simp [hChild] at hGet
      | some q =>
        rw [hChild, Option.map_some, Option.some.injEq] at hGet
        subst p
        have hRec := ih child (ordinaryClockChild_size t j) n q hChild
        dsimp only at hRec
        have hRoot := actual_ordinary_child_leaf_prefix_bounds t.val j before after hSplit
        dsimp only at hRoot
        have hAt := actual_ordinary_child_at_physical_address t.val j
        have hMark : (ordinaryRootDegreeMark r.1).2 ≤ 1 := by
          change redBit (ordinaryRootTagPatch r.1) ≤ 1
          unfold redBit
          split <;> omega
        have hBefore : ((before.flatMap g).map Prod.snd).sum =
            (before.map fun k => (r.2.2 k).1.numLeaves).sum := by
          rw [sum_redMarks_flatMap_clock]
          have hChildSum (k : OrdinaryRootBlackSlot r.1.1 r.1.2) :
              (((g k).map Prod.snd).sum) = (r.2.2 k).1.numLeaves :=
            ordinaryMarkedWordReadout_red_sum (ordinaryClockChild t k)
          simp only [hChildSum]
        change contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) ((addr :: q).flatten) ≤
            (((ordinaryRootDegreeMark r.1 :: ord.flatMap g).take (i + 1)).map Prod.snd).sum ∧
          (((ordinaryRootDegreeMark r.1 :: ord.flatMap g).take (i + 1)).map Prod.snd).sum ≤
            contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) ((addr :: q).flatten) +
              (addr :: q).length
        rw [List.take_succ_cons, hTake, List.map_cons, List.sum_cons, List.map_append,
          List.sum_append, hBefore, List.flatten_cons, contourLeafPrefixCount_append hAt,
          List.length_cons]
        dsimp only [r, g, child, ordinaryClockChild] at hRec hMark ⊢
        exact ⟨by omega, by omega⟩

/-- At each actual ordinary preorder entry, the end of the directed
physical visit is within explicit depth errors of the marked leaf prefix
divided by the total original physical leaf count. -/
theorem actualOrdinaryMarkedWordReadout_physical_entry_near_red_prefix
    (t : OrdinaryExplorationTree) (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ p : List (List Bool), (actualOrdinaryPreorderPortPaths t)[i]? = some p ∧
      p.length = ordinaryArityLadderCount ((ordinaryMarkedWordReadout t.val.val).map Prod.fst) i ∧
      ∃ (j : Fin (finiteContourEdgeVisits t.val.val).length) (s : I),
        (s : ℝ) = ((j.val : ℝ) + 1) / (finiteContourEdgeVisits t.val.val).length ∧
        (finiteContourEdgeVisits t.val.val).get j = (p.flatten, true) ∧
        finiteContourHeightPath t.val.val s = (p.flatten.length : ℝ) + 1 ∧
        |(s : ℝ) - ((((ordinaryMarkedWordReadout t.val.val).take i).map Prod.snd).sum : ℝ) /
            t.val.val.1.numLeaves| ≤
          ((p.flatten.length : ℝ) + 3) / (finiteContourEdgeVisits t.val.val).length +
            (p.length : ℝ) / t.val.val.1.numLeaves := by
  obtain ⟨p, hp, hDepth, j, s, hs, hj, hHeight, hTime⟩ :=
    actualOrdinaryMarkedWordReadout_physical_entry_near_leaf_proportion t i hi
  refine ⟨p, hp, hDepth, j, s, hs, hj, hHeight, ?_⟩
  let a := contourLeafPrefixCount (decode t.val.val.1 t.val.val.2) p.flatten
  let b := (((ordinaryMarkedWordReadout t.val.val).take i).map Prod.snd).sum
  let N := t.val.val.1.numLeaves
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (BinaryTree.numLeaves_pos _)
  obtain ⟨hAB, hBA⟩ := actualOrdinaryPreorderPortPaths_leaf_prefix_bounds t i p hp
  change a ≤ b at hAB
  change b ≤ a + p.length at hBA
  have hAB' : (a : ℝ) ≤ b := by exact_mod_cast hAB
  have hBA' : (b : ℝ) ≤ a + p.length := by exact_mod_cast hBA
  have hDiff : |(a : ℝ) / N - (b : ℝ) / N| ≤ (p.length : ℝ) / N := by
    rw [← sub_div, abs_div, abs_of_pos hN, abs_of_nonpos (sub_nonpos.mpr hAB')]
    exact div_le_div_of_nonneg_right (by linarith only [hBA']) hN.le
  exact (abs_sub_le (s : ℝ) ((a : ℝ) / N) ((b : ℝ) / N)).trans (add_le_add hTime hDiff)

end OrdinaryOffspring
end WP.V5.Brownian.BC
