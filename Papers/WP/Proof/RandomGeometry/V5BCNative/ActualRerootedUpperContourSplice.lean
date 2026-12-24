import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteForestUpperContourSplice

/-! After rooting at the original physical leaf in the upper child,
cutting at the actual seam removes precisely one original DFS block. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot ActualParentTree HeadBlob BoundaryPayload
open WP.V5.Brownian.BC.Geometry

/-- Replace the selected finite downward part by the attaching folded leaf. -/
def pruneAtOriginalContourAddress : AngleTree → List Bool → AngleTree
  | _,[] => .nil
  | .nil,_ :: _ => .nil
  | .node ab l r,false :: p => .node ab (pruneAtOriginalContourAddress l p) r
  | .node ab l r,true :: p => .node ab l (pruneAtOriginalContourAddress r p)

/-- Before and after pruning, the untouched contour visits are literally
identical. The deleted subtree is replaced by the two attaching visits. -/
theorem contourEdgeVisits_pruneAtOriginalContourAddress {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) :
    ∃ before after : List (List Bool × Bool),
      contourEdgeVisits T =
        before ++ (contourEdgeVisits U).map (fun q => (p ++ q.1,q.2)) ++ after ∧
      contourEdgeVisits (pruneAtOriginalContourAddress T p) =
        before ++ [(p,true),(p,false)] ++ after := by
  induction p generalizing T with
  | nil =>
    have hEq : T = U := Option.some.inj h
    subst T
    exact ⟨[],[],by simp,by simp [pruneAtOriginalContourAddress,contourEdgeVisits]⟩
  | cons b p ih =>
    cases T with
    | nil =>
      simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild] at h
      rw [List.foldl_fixed' (a := (none : Option AngleTree)) (fun _ => rfl)] at h
      cases h
    | node ab l r =>
      cases b
      · have h' : treeAfter l p = some U := h
        obtain ⟨before,after,hFull,hPruned⟩ := ih h'
        let pref (q : List Bool × Bool) := (false :: q.1,q.2)
        let suffix := (contourEdgeVisits r).map (fun q => (true :: q.1,q.2)) ++ [([],false)]
        refine ⟨([],true) :: before.map pref,after.map pref ++ suffix,?_,?_⟩
        · simp only [contourEdgeVisits,hFull,List.map_append,List.map_map,pref,suffix,
            List.append_assoc,List.cons_append,List.nil_append]
          rfl
        · simp only [pruneAtOriginalContourAddress,contourEdgeVisits,hPruned,List.map_append,
            List.map_cons,pref,suffix,List.append_assoc,List.cons_append,
            List.nil_append]
      · have h' : treeAfter r p = some U := h
        obtain ⟨before,after,hFull,hPruned⟩ := ih h'
        let pref (q : List Bool × Bool) := (true :: q.1,q.2)
        let prior := ([],true) :: (contourEdgeVisits l).map (fun q => (false :: q.1,q.2))
        refine ⟨prior ++ before.map pref,after.map pref ++ [([],false)],?_,?_⟩
        · simp only [contourEdgeVisits,hFull,List.map_append,List.map_map,pref,prior,
            List.append_assoc,List.cons_append,List.nil_append]
          rfl
        · simp only [pruneAtOriginalContourAddress,contourEdgeVisits,hPruned,List.map_append,
            List.map_cons,pref,prior,List.append_assoc,List.cons_append,
            List.nil_append]

/-- Pruning leaves all original upper-side trace labels unchanged,
including the attaching edge label at the cut itself. -/
theorem trace_labels_pruneAtOriginalContourAddress (c : Code) (T : AngleTree)
    (p q : List Bool) (L : ℝ) (hq : ¬ p <+: q ∨ q = p) :
    (traceFrom c (.finite (pruneAtOriginalContourAddress T p),L) q).map Prod.snd =
      (traceFrom c (.finite T,L) q).map Prod.snd := by
  induction p generalizing T q L with
  | nil =>
    have hEmpty : q = [] := by simpa only [List.nil_prefix,not_true_eq_false,false_or] using hq
    subst q
    rfl
  | cons b p ih =>
    cases q with
    | nil => rfl
    | cons b' q =>
      cases T with
      | nil => rfl
      | node ab l r =>
        have hWithin (hb : b' = b) : ¬ p <+: q ∨ q = p := by
          subst b'
          simpa only [List.cons_prefix_cons,eq_self,true_and,List.cons.injEq] using hq
        cases b <;> cases b'
        · exact ih l q (L + leftLabelIncrement ab.1 ab.2) (hWithin rfl)
        · rfl
        · rfl
        · exact ih r q (L + rightLabelIncrement ab.1 ab.2) (hWithin rfl)

private def upperAnglesAtCut (T A : AngleTree) : List Bool → Option AngleTree
  | [] => some A
  | b :: p => match T with
    | .nil => none
    | .node ab l r => if b then upperAnglesAtCut r (.node (rotateAngles (rotateAngles ab)) A l) p
      else upperAnglesAtCut l (.node (rotateAngles ab) r A) p

private theorem upperAnglesAtCut_prune (T A : AngleTree) (p : List Bool) :
    upperAnglesAtCut (pruneAtOriginalContourAddress T p) A p = upperAnglesAtCut T A p := by
  induction p generalizing T A with
  | nil => cases T <;> rfl
  | cons b p ih =>
    cases T with
    | nil => rfl
    | node ab l r =>
      cases b
      · exact ih l (.node (rotateAngles ab) r A)
      · exact ih r (.node (rotateAngles (rotateAngles ab)) A l)

private theorem nodeCutCoordinates_decode_upper_actual (s a : Shape) (v : NodeIndex s)
    (x : Coordinates s) (y : Coordinates a) :
    upperAnglesAtCut (decode s x) (decode a y) (nodeAddress s v) =
      some (decode (nodeCutShapes s a v).2 (nodeCutCoordinates s a v (x,y)).2) := by
  induction s generalizing a with
  | nil => cases v; rfl
  | node u l r hl hr =>
    cases u
    rcases v with _ | (v | v)
    · rfl
    · let z := (WP.V5.BC.splitBranch r a).symm
        (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)
      have h := hl (.node () r a) v (leftCoordinates l r x) z
      have hz : decode (.node () r a) z =
          .node (rotateAngles (firstAngles l r x)) (decode r (rightCoordinates l r x))
            (decode a y) := by
        dsimp only [z,decode]
        rw [packed_first,packed_left,packed_right]
      rw [hz] at h
      change _ = some (decode _ (nodeCutCoordinates l (.node () r a) v
        (turnBranch l r a (x,y))).2)
      rw [turnBranch_apply]
      exact h
    · let z := (WP.V5.BC.splitBranch a l).symm
        (rotateAngles (rotateAngles (firstAngles l r x)),y,leftCoordinates l r x)
      have h := hr (.node () a l) v (rightCoordinates l r x) z
      have hz : decode (.node () a l) z = .node (rotateAngles (rotateAngles (firstAngles l r x)))
          (decode a y) (decode l (leftCoordinates l r x)) := by
        dsimp only [z,decode]
        rw [packed_first,packed_left,packed_right]
      rw [hz] at h
      change _ = some (decode _ (nodeCutCoordinates r (.node () a l) v
        (turnBranch r a l ((turnBranch l r a (x,y)).swap))).2)
      have he : turnBranch r a l ((turnBranch l r a (x,y)).swap) =
          (rightCoordinates l r x,z) := by
        rw [turnBranch_apply]
        change turnBranch r a l (((WP.V5.BC.splitBranch r a).symm
          (rotateAngles (firstAngles l r x),rightCoordinates l r x,y)),
          leftCoordinates l r x) = _
        rw [turnBranch_apply,packed_left,packed_first,packed_right]
      rw [he]
      exact h

/-- The pruned contour viewed from the actual seam has exactly the input
upper child's angular tree, at any allowed original physical root rank. -/
theorem actual_rerooted_upper_child_contour_seam (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let T := forestRerootTree d k.val
    let U := forestUpTree d
    let D := forestDownTree d
    ∃ (v : NodeIndex T.1) (before after : List (List Bool × Bool)),
      let p := nodeAddress T.1 v
      parentCut T v ∧
      finiteContourEdgeVisits T =
        before ++ (finiteContourEdgeVisits D).map (fun q => (p ++ q.1,q.2)) ++ after ∧
      contourEdgeVisits (pruneAtOriginalContourAddress (decode T.1 T.2) p) =
        before ++ [(p,true),(p,false)] ++ after ∧
      upperAnglesAtCut (pruneAtOriginalContourAddress (decode T.1 T.2) p) .nil p =
        some (decode U.1 U.2) ∧
      ∀ q : List Bool, (¬ p <+: q ∨ q = p) →
        (traceFrom (.inl T) (.finite (pruneAtOriginalContourAddress (decode T.1 T.2) p),0) q).map
          Prod.snd = (trace (.inl T) q).map Prod.snd := by
  intro T U D
  obtain ⟨v,hv,hDown,hUp⟩ := forestReroot_incoming_black_cut d k hK hBlack hCells hChildren hStrict
  have hCut := nodeCutCoordinates_decode_lower T.1 .nil v (T.2,WP.V5.BC.emptyCoordinates)
  change treeAfter (decode T.1 T.2) (nodeAddress T.1 v) =
    some (decode (incomingCutHalves T v).1.1 (incomingCutHalves T v).1.2) at hCut
  rw [←hDown] at hCut
  obtain ⟨before,after,hFull,hPruned⟩ := contourEdgeVisits_pruneAtOriginalContourAddress hCut
  refine ⟨v,before,after,hv,hFull,hPruned,?_,?_⟩
  · rw [upperAnglesAtCut_prune]
    have hu := nodeCutCoordinates_decode_upper_actual T.1 .nil v T.2 WP.V5.BC.emptyCoordinates
    change _ = some (decode (incomingCutHalves T v).2.1 (incomingCutHalves T v).2.2) at hu
    rwa [←hUp] at hu
  · intro q hq
    exact trace_labels_pruneAtOriginalContourAddress _ _ _ q 0 hq

private theorem treeAfter_pruned_at_cut {T U : AngleTree} {p : List Bool}
    (h : treeAfter T p = some U) :
    treeAfter (pruneAtOriginalContourAddress T p) p = some .nil := by
  induction p generalizing T with
  | nil => cases T <;> rfl
  | cons b p ih =>
    cases T with
    | nil =>
      simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild] at h
      rw [List.foldl_fixed' (fun _ => rfl)] at h
      cases h
    | node ab L R => cases b <;> exact ih h

private theorem treeAfter_actual_node {s : Shape} {x : Coordinates s} {p : List Bool}
    {U : AngleTree} (h : treeAfter (decode s x) p = some U) :
    ∃ v : NodeIndex s, nodeAddress s v = p := by
  induction p generalizing s with
  | nil => exact ⟨nodeRootIndex s,nodeRoot_address s⟩
  | cons b p ih =>
    cases s with
    | nil =>
      simp only [decode,treeAfter,List.foldl_cons,Option.bind_some,treeChild] at h
      rw [List.foldl_fixed' (fun _ => rfl)] at h
      cases h
    | node u L R =>
      cases u
      cases b
      · have hL : treeAfter (decode L (leftCoordinates L R x)) p = some U := h
        obtain ⟨v,hv⟩ := ih hL
        exact ⟨.inr (.inl v),congrArg (false :: ·) hv⟩
      · have hR : treeAfter (decode R (rightCoordinates L R x)) p = some U := h
        obtain ⟨v,hv⟩ := ih hR
        exact ⟨.inr (.inr v),congrArg (true :: ·) hv⟩

private theorem finiteTree_eq_of_decode_eq (t u : FiniteTree)
    (h : decode t.1 t.2 = decode u.1 u.2) : t = u :=
  (ComponentPruning.pack_decode t.1 t.2).symm.trans
    ((congrArg ComponentPruning.packAngleTree h).trans (ComponentPruning.pack_decode u.1 u.2))

private def contourCutUpperRankOffset : AngleTree → List Bool → ℕ
  | .nil, _ => 0
  | .node _ _ _, [] => 0
  | .node _ L R, false :: p => R.numLeaves + contourCutUpperRankOffset L p
  | .node _ _ R, true :: p => contourCutUpperRankOffset R p

private theorem contourCutUpperRankOffset_prune (T : AngleTree) (p : List Bool) :
    contourCutUpperRankOffset (pruneAtOriginalContourAddress T p) p =
      contourCutUpperRankOffset T p := by
  induction p generalizing T with
  | nil => cases T <;> rfl
  | cons b p ih =>
    cases T with
    | nil => rfl
    | node ab L R => cases b <;> simp [pruneAtOriginalContourAddress,contourCutUpperRankOffset,ih]

private theorem nodeCut_upper_old_leaf_rank (s a : Shape) (v : NodeIndex s)
    (x : Coordinates s) (j : LeafNodeIndex a) (w : LeafNodeIndex (nodeCutShapes s a v).2)
    (h : nodeCutVertexEquiv s a v (.inr (embedLeafNode a j)) =
      .inr (embedLeafNode (nodeCutShapes s a v).2 w)) :
    (leafNodeOrder (nodeCutShapes s a v).2 w).val = (leafNodeOrder a j).val +
      contourCutUpperRankOffset (decode s x) (nodeAddress s v) := by
  induction s generalizing a with
  | nil =>
    cases v
    have hh : embedLeafNode a j = embedLeafNode a w := Sum.inr.inj h
    have hw : j = w := by
      apply Sum.inr.inj
      apply (nodePartition a).symm.injective
      simpa only [nodePartition_leaf] using hh
    change (leafNodeOrder a w).val = (leafNodeOrder a j).val + 0
    rw [hw,Nat.add_zero]
  | node u L R ihL ihR =>
    cases u
    rcases v with _ | (v | v)
    · have hh : embedLeafNode a j = embedLeafNode a w := Sum.inr.inj h
      have hw : j = w := by
        apply Sum.inr.inj
        apply (nodePartition a).symm.injective
        simpa only [nodePartition_leaf] using hh
      change (leafNodeOrder a w).val = (leafNodeOrder a j).val + 0
      rw [hw,Nat.add_zero]
    · have hh := ihL (.node () R a) v (leftCoordinates L R x) (.inr j) w h
      have hSize : (decode R (rightCoordinates L R x)).numLeaves = R.numLeaves := by
        rw [FirstCut.native_decode_legacy,WP.V5.BC.decode_numLeaves]
      change (leafNodeOrder (nodeCutShapes L (.node () R a) v).2 w).val = _ at hh
      change (leafNodeOrder (nodeCutShapes L (.node () R a) v).2 w).val =
        (leafNodeOrder a j).val + ((decode R (rightCoordinates L R x)).numLeaves +
        contourCutUpperRankOffset (decode L (leftCoordinates L R x)) (nodeAddress L v))
      change _ = R.numLeaves + (leafNodeOrder a j).val + _ at hh
      rw [hSize,hh]
      omega
    · exact ihR (.node () a L) v (rightCoordinates L R x) (.inl j) w h

private theorem incomingCut_originalRootRank_eq_contourOffset (t : FiniteTree) (v : NodeIndex t.1) :
    incomingCut_originalRootRank t v =
      contourCutUpperRankOffset (decode t.1 t.2) (nodeAddress t.1 v) := by
  let a := (incomingCut_upperOriginalLeaf t v).choose
  have h := (incomingCut_upperOriginalLeaf t v).choose_spec
  have he := nodeCut_upper_old_leaf_rank t.1 .nil v t.2 () a h
  change incomingCut_originalRootRank t v = 0 + _ at he
  simpa only [zero_add] using he

/-- At the supplied actual seam, keep the upper angular code and
reroot it by the true local physical leaf rank. -/
theorem actual_rerooted_upper_pruning_is_original_child_reroot_at (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (v : NodeIndex (forestRerootTree d k.val).1)
    (hHead : (forestRerootSewnDiagram d k.val).vertices
      (.inl (nodeRootIndex (forestDownTree d).1)) = .inr v)
    (hUp : forestUpTree d = (incomingCutHalves (forestRerootTree d k.val) v).2) :
    let T := forestRerootTree d k.val
    let U := forestUpTree d
    let p := nodeAddress T.1 v
    let u := ComponentPruning.packAngleTree (pruneAtOriginalContourAddress (decode T.1 T.2) p)
    (∃ i : NodeIndex u.1, nodeAddress u.1 i = p ∧ incomingCutHalves u i = (finiteEmptyTree,U)) ∧
    let A := swingFiniteTree U finiteEmptyTree
    (⟨afterLeafSuccessors A.1 k.val, afterLeafSuccessorsCoordinates A.1 k.val A.2⟩ : FiniteTree) = u := by
  intro T U p u
  let V := pruneAtOriginalContourAddress (decode T.1 T.2) p
  have hDown := nodeCutCoordinates_decode_lower T.1 .nil v (T.2,WP.V5.BC.emptyCoordinates)
  have hp : treeAfter V p = some .nil := treeAfter_pruned_at_cut hDown
  have hV : decode u.1 u.2 = V := ComponentPruning.decode_pack V
  obtain ⟨i,hi⟩ := treeAfter_actual_node (hV.symm ▸ hp)
  have hA := nodeCutCoordinates_decode_lower u.1 .nil i (u.2,WP.V5.BC.emptyCoordinates)
  change treeAfter (decode u.1 u.2) (nodeAddress u.1 i) =
    some (decode (incomingCutHalves u i).1.1 (incomingCutHalves u i).1.2) at hA
  rw [hV,hi,hp] at hA
  have hLower : (incomingCutHalves u i).1 = finiteEmptyTree :=
    finiteTree_eq_of_decode_eq _ _ (Option.some.inj hA).symm
  have hB := nodeCutCoordinates_decode_upper_actual u.1 .nil i u.2 WP.V5.BC.emptyCoordinates
  change upperAnglesAtCut (decode u.1 u.2) .nil (nodeAddress u.1 i) =
    some (decode (incomingCutHalves u i).2.1 (incomingCutHalves u i).2.2) at hB
  have hUpperFull := nodeCutCoordinates_decode_upper_actual T.1 .nil v T.2 WP.V5.BC.emptyCoordinates
  change upperAnglesAtCut (decode T.1 T.2) .nil p =
    some (decode (incomingCutHalves T v).2.1 (incomingCutHalves T v).2.2) at hUpperFull
  rw [← hUp] at hUpperFull
  have hUpper : upperAnglesAtCut V .nil p = some (decode U.1 U.2) :=
    (upperAnglesAtCut_prune (decode T.1 T.2) .nil p).trans hUpperFull
  rw [hV,hi,hUpper] at hB
  have hUpper' : (incomingCutHalves u i).2 = U :=
    finiteTree_eq_of_decode_eq _ _ (Option.some.inj hB).symm
  have hPair : incomingCutHalves u i = (finiteEmptyTree,U) := Prod.ext hLower hUpper'
  refine ⟨⟨i,hi,hPair⟩,?_⟩
  let B := incomingCutAssembly u i
  let L := (incomingCutHalves u i).1
  let H := (incomingCutHalves u i).2
  let a := (incomingCut_upperOriginalLeaf u i).choose
  let l : LeafIndex B.1 := swingBoundaryEquiv H.1 L.1 (.inl a)
  have hLeaf : incomingCutAssemblyVertices u i (.inl ()) = vertexPartitionEquiv B.1 (.inr l) := by
    have hE : incomingCutVertexEquiv u i (.inl ()) = .inr (embedLeafNode H.1 a) :=
      (incomingCut_upperOriginalLeaf u i).choose_spec
    change swingNodeEquiv H.1 L.1 ((Equiv.sumComm _ _) (incomingCutVertexEquiv u i (.inl ()))) = _
    rw [hE]
    exact swingNode_leaf H.1 L.1 (.inl a)
  obtain ⟨n,⟨hRoot,_,hReroot⟩,_⟩ := incomingCutAssembly_original_root u i
  rw [hLeaf] at hRoot
  have hn : n.val = incomingCut_originalRootRank u i := by
    have he := (afterLeafSuccessorsVertices_at_incoming_iff B.1 n l).mp hRoot
    exact (congrArg Fin.val he).symm.trans (swingBoundary_rank H.1 L.1 (.inl a))
  have hRank : incomingCut_originalRootRank u i = incomingCut_originalRootRank T v := by
    rw [incomingCut_originalRootRank_eq_contourOffset u i,
      incomingCut_originalRootRank_eq_contourOffset T v,hV,hi]
    exact contourCutUpperRankOffset_prune (decode T.1 T.2) p
  have hnOrig : n.val = k.val := hn.trans
    (hRank.trans (forestRerootSewnDiagram_rank_of_cut d k hK v hHead).symm)
  have hAssembly : incomingCutAssembly u i = swingFiniteTree U finiteEmptyTree := by
    unfold incomingCutAssembly
    rw [hPair]
    rfl
  let R (A : FiniteTree) (m : ℕ) : FiniteTree :=
    ⟨afterLeafSuccessors A.1 m,afterLeafSuccessorsCoordinates A.1 m A.2⟩
  have hOld : R (incomingCutAssembly u i) n.val = u := hReroot
  rw [hnOrig,hAssembly] at hOld
  exact hOld

/-- Pruning at the actual upper-child seam keeps the literal upper angle
code, rerooted at a genuine original leaf within that same child. -/
theorem actual_rerooted_upper_pruning_is_original_child_reroot (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let T := forestRerootTree d k.val
    let U := forestUpTree d
    ∃ v : NodeIndex T.1,
      let p := nodeAddress T.1 v
      let u := ComponentPruning.packAngleTree (pruneAtOriginalContourAddress (decode T.1 T.2) p)
      (∃ i : NodeIndex u.1, nodeAddress u.1 i = p ∧ incomingCutHalves u i = (finiteEmptyTree,U)) ∧
      let A := swingFiniteTree U finiteEmptyTree
      (⟨afterLeafSuccessors A.1 k.val,
        afterLeafSuccessorsCoordinates A.1 k.val A.2⟩ : FiniteTree) = u := by
  intro T U
  obtain ⟨v,hHead,_,_,hUp⟩ :=
    forestReroot_incoming_black_cut_with_head d k hK hBlack hCells hChildren hStrict
  exact ⟨v,actual_rerooted_upper_pruning_is_original_child_reroot_at d k hK v hHead hUp⟩

end WP.V5.Brownian.BC.FiniteForestCoding
