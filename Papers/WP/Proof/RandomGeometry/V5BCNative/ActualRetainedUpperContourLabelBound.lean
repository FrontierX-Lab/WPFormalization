import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourUniformSignedLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourHeightBound

/-! The genuine retained-child seam has a same-time raw signed-label
error bounded by the complete side visit count and the original local angle cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common HeadBlob BoundaryPayload CyclicReroot VertexRoot StarFactor SelectedChildJoint
open WP.V5.Brownian.BC.Geometry

private theorem treeAfter_pruned_strict_descendant (T : AngleTree) (p : List Bool)
    (b : Bool) (q : List Bool) :
    treeAfter (pruneAtOriginalContourAddress T p) (p ++ b :: q) = none := by
  have hEmpty (a : Bool) (r : List Bool) : treeAfter (.nil : AngleTree) (a :: r) = none := by
    simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild]
    rw [List.foldl_fixed' (fun _ => rfl)]
  induction p generalizing T with
  | nil => simpa only [pruneAtOriginalContourAddress,List.nil_append] using hEmpty b q
  | cons a p ih =>
    cases T with
    | nil => exact hEmpty a _
    | node ab L R => cases a <;> exact ih _

private theorem pruned_contour_visit_keeps_label (t : FiniteTree) (p : List Bool)
    (q : List Bool × Bool)
    (hq : q ∈ contourEdgeVisits (pruneAtOriginalContourAddress (decode t.1 t.2) p)) :
    let V := pruneAtOriginalContourAddress (decode t.1 t.2) p
    let u := ComponentPruning.packAngleTree V
    ((trace (.inl u) q.1).map Prod.snd).getD 0 =
      ((trace (.inl t) q.1).map Prod.snd).getD 0 := by
  intro V u
  have hValid : (treeAfter V q.1).isSome := by
    have hMem : q ∈ (contourEdgeVisits V).filter (fun r => decide (r.1 = q.1)) := by
      simpa only [List.mem_filter,decide_true, and_true] using hq
    rw [contourEdgeVisits_filter_address] at hMem
    by_contra! h
    simp [h] at hMem
  have hp : ¬ p <+: q.1 ∨ q.1 = p := by
    by_cases he : p <+: q.1
    · obtain ⟨w,hw⟩ := he
      cases w with
      | nil => exact Or.inr (by simpa only [List.append_nil] using hw.symm)
      | cons b r =>
        rw [← hw,treeAfter_pruned_strict_descendant] at hValid
        contradiction
    · exact Or.inl he
  change ((traceFrom (.inl u) (.finite (decode u.1 u.2),0) q.1).map Prod.snd).getD 0 = _
  rw [show decode u.1 u.2 = V from ComponentPruning.decode_pack V,
    traceFrom_finite_sameCode (.inl u) (.inl t) V 0 q.1]
  exact congrArg (fun x : Option ℝ => x.getD 0)
    (trace_labels_pruneAtOriginalContourAddress (.inl t) (decode t.1 t.2) p q.1 0 hp)

/-- Compare the literal ordinary signed values of the same-root pruned
contour and the unpruned tree at all the same times. -/
theorem actual_rerooted_upper_child_contour_raw_label_bound (d : FiniteForestSeed)
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2)
    (ε : ℝ) (hε : 0 < ε) (hCutoff : ε ≤ Real.pi / 2)
    (hGood : forestRerootTree d k.val ∉ originalContourSmallAngleEvent ε) :
    let T := forestRerootTree d k.val
    ∃ v : NodeIndex T.1,
      let u := ComponentPruning.packAngleTree
        (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
      u.1.numLeaves = (forestUpTree d).1.numLeaves ∧ u.1.numLeaves ≤ T.1.numLeaves ∧
      0 ≤ 2 * (2 * Real.log (Real.pi / (2 * ε))) ∧
      (∀ s : I, |finiteSignedLabelVisitValue T s - finiteSignedLabelVisitValue u s| ≤
        ((4 * (T.1.numLeaves - u.1.numLeaves) : ℕ) : ℝ) *
          (2 * (2 * Real.log (Real.pi / (2 * ε))))) ∧
      ∀ s : I, |finiteSignedLabelVisitValue u s| ≤
        4 * ((T.1.numLeaves : ℝ) + 1) * (2 * (2 * Real.log (Real.pi / (2 * ε)))) := by
  intro T
  obtain ⟨v,before,after,_,hFull,hShort,_,_⟩ :=
    actual_rerooted_upper_child_contour_seam d k hK hBlack hCells hChildren hStrict
  let D := forestDownTree d
  let p := nodeAddress T.1 v
  let V := pruneAtOriginalContourAddress (decode T.1 T.2) p
  let u := ComponentPruning.packAngleTree V
  let middle := (finiteContourEdgeVisits D).map (fun q => (p ++ q.1,q.2))
  let L (q : List Bool × Bool) := ((trace (.inl T) q.1).map Prod.snd).getD 0
  let l := L (p,true)
  have hl : L (p,false) = l := rfl
  change finiteContourEdgeVisits T = before ++ middle ++ after at hFull
  have hU : finiteContourEdgeVisits u = before ++ [(p,true),(p,false)] ++ after := by
    change contourEdgeVisits (decode u.1 u.2) = _
    rw [ComponentPruning.decode_pack V]
    exact hShort
  have hLong : finiteContourSignedVisitLabels T = before.map L ++ middle.map L ++ after.map L := by
    unfold finiteContourSignedVisitLabels
    rw [hFull,List.map_append,List.map_append]
  have hShortLabels : finiteContourSignedVisitLabels u = before.map L ++ [l,l] ++ after.map L := by
    unfold finiteContourSignedVisitLabels
    have he : (finiteContourEdgeVisits u).map
        (fun q => ((trace (.inl u) q.1).map Prod.snd).getD 0) =
        (finiteContourEdgeVisits u).map L := by
      apply List.map_congr_left
      intro q hq
      apply pruned_contour_visit_keeps_label T p q
      change q ∈ contourEdgeVisits (decode u.1 u.2) at hq
      rwa [ComponentPruning.decode_pack V] at hq
    rw [he,hU,List.map_append,List.map_append]
    rfl
  have hDL : middle.length = 4 * D.1.numLeaves - 2 := by
    dsimp only [middle]
    rw [List.length_map,finiteContourEdgeVisits_length]
  have hMiddleLen : 2 ≤ middle.length := by rw [hDL]; have := D.1.numLeaves_pos; omega
  have hMiddleLen' : 2 ≤ (middle.map L).length := by simpa using hMiddleLen
  have hEndpoints := contourEdgeVisits_head_last (decode D.1 D.2)
  have hMH : (middle.map L).head? = some l := by
    dsimp [middle]
    rw [List.head?_map,List.head?_map]
    change Option.map L (Option.map _ (contourEdgeVisits (decode D.1 D.2)).head?) = _
    rw [hEndpoints.1]
    simp [l]
  have hML : (middle.map L).getLast? = some l := by
    dsimp [middle]
    rw [List.getLast?_map,List.getLast?_map]
    change Option.map L (Option.map _ (contourEdgeVisits (decode D.1 D.2)).getLast?) = _
    rw [hEndpoints.2]
    simp [hl]
  let K := 2 * (2 * Real.log (Real.pi / (2 * ε)))
  have hKN : 0 ≤ K := by
    dsimp only [K]
    have h : 0 ≤ Real.log (Real.pi / (2 * ε)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    positivity
  have hChain := actual_contour_consecutive_signed_labels_le_log ε hε T hCutoff hGood
  rw [hLong] at hChain
  have hCountT := congrArg List.length hFull
  have hCountU := congrArg List.length hU
  simp only [List.length_append,finiteContourEdgeVisits_length,List.length_cons,List.length_nil]
    at hCountT hCountU
  have hGap : middle.length - 2 = 4 * (T.1.numLeaves - u.1.numLeaves) := by
    have := T.1.numLeaves_pos
    have := u.1.numLeaves_pos
    omega
  have hT : T.1.numLeaves = (fullForestTree d).1.numLeaves :=
    afterLeafSuccessors_numLeaves _ _
  have hU' : u.1.numLeaves = (forestUpTree d).1.numLeaves := by
    have hNodes := swingLeft_numNodes (forestUpTree d).1 D.1
    change (fullForestTree d).1.numNodes = (forestUpTree d).1.numNodes + D.1.numNodes at hNodes
    have := BinaryTree.numLeaves_eq_numNodes_succ (fullForestTree d).1
    have := BinaryTree.numLeaves_eq_numNodes_succ (forestUpTree d).1
    have := BinaryTree.numLeaves_eq_numNodes_succ D.1
    have := T.1.numLeaves_pos
    have := u.1.numLeaves_pos
    have := D.1.numLeaves_pos
    omega
  have hUS : u.1.numLeaves ≤ T.1.numLeaves := by
    have := T.1.numLeaves_pos
    have := u.1.numLeaves_pos
    omega
  refine ⟨v,hU',hUS,hKN,?_,?_⟩
  · intro s
    have he := original_signed_label_splice_absolute_bound (before.map L) (middle.map L)
      (after.map L) l K hMH hML hMiddleLen' hKN hChain s
    dsimp only [finiteSignedLabelVisitValue]
    rw [hLong,hShortLabels]
    simpa only [List.length_map,hGap] using he
  · intro s
    have hZero : (before.map L ++ middle.map L ++ after.map L).head? = some 0 := by
      rw [← hLong,finiteContourSignedVisitLabels,List.head?_map]
      change Option.map _ (contourEdgeVisits (decode T.1 T.2)).head? = _
      rw [(contourEdgeVisits_head_last _).1]
      rfl
    have he := original_signed_label_splice_short_absolute_bound (before.map L) (middle.map L)
      (after.map L) l K hMH hML hMiddleLen' hKN hZero hChain s
    dsimp only [finiteSignedLabelVisitValue]
    rw [hShortLabels]
    refine he.trans (mul_le_mul_of_nonneg_right ?_ hKN)
    rw [← hLong,finiteContourSignedVisitLabels,List.length_map,finiteContourEdgeVisits_length]
    exact_mod_cast (by omega : 4 * T.1.numLeaves - 2 ≤ 4 * (T.1.numLeaves + 1))

end WP.V5.Brownian.BC.FiniteForestCoding
