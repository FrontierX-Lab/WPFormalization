import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperNormalizedLabels
import Batteries.Tactic.OpenPrivate

/-! Keep the actual physical child selected by the sewn diagram throughout the label estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common HeadBlob BoundaryPayload CyclicReroot VertexRoot StarFactor SelectedChildJoint
open WP.V5.Brownian.BC.Geometry

open private pruned_contour_visit_keeps_label from
  Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRetainedUpperContourLabelBound

set_option maxHeartbeats 1500000 in
-- The sewn cut and the physical label comparison share a dependent vertex index.
theorem original_upper_raw_label_at_child (d : FiniteForestSeed)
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
      physicalLeafReroot (forestUpTree d) (k.val+1) = u ∧
      u.1.numLeaves = (forestUpTree d).1.numLeaves ∧ u.1.numLeaves ≤ T.1.numLeaves ∧
      0 ≤ 2 * (2 * Real.log (Real.pi / (2 * ε))) ∧
      (∀ s : I, |finiteSignedLabelVisitValue T s - finiteSignedLabelVisitValue u s| ≤
        ((4 * (T.1.numLeaves - u.1.numLeaves) : ℕ) : ℝ) *
          (2 * (2 * Real.log (Real.pi / (2 * ε))))) ∧
      ∀ s : I, |finiteSignedLabelVisitValue u s| ≤
        4 * ((T.1.numLeaves : ℝ) + 1) * (2 * (2 * Real.log (Real.pi / (2 * ε)))) := by
  intro T
  obtain ⟨v,hHead,_,hDown,hUp⟩ :=
    forestReroot_incoming_black_cut_with_head d k hK hBlack hCells hChildren hStrict
  have hRot := (actual_rerooted_upper_pruning_is_original_child_reroot_at d k hK v hHead hUp).2
  change physicalLeafReroot (swingFiniteTree (forestUpTree d) finiteEmptyTree) k.val = _ at hRot
  rw [physicalLeafReroot_swing_empty] at hRot
  have hCut := nodeCutCoordinates_decode_lower T.1 .nil v (T.2,WP.V5.BC.emptyCoordinates)
  change treeAfter (decode T.1 T.2) (nodeAddress T.1 v) =
    some (decode (incomingCutHalves T v).1.1 (incomingCutHalves T v).1.2) at hCut
  rw [← hDown] at hCut
  obtain ⟨before,after,hFull,hShort⟩ := contourEdgeVisits_pruneAtOriginalContourAddress hCut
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
  refine ⟨v,hRot,hU',hUS,hKN,?_,?_⟩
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
