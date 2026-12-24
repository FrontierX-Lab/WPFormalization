import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourCyclicReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourSpliceUniformHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualRerootedUpperContourSplice
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideChartPoints

/-! The actual upper-child contour has an explicit uniform height error
controlled by the complete side mass in the original finite forest. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySideBaseProposal
open WP.V5.Brownian.BC.Geometry

/-- The normalized contour height bound at the supplied actual seam. -/
theorem actual_rerooted_upper_child_contour_height_bound_at (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, forestUpTree d))
    (k : Fin ((fullForestTree d).1.numLeaves + 1))
    (v : NodeIndex (forestRerootTree d k.val).1)
    (hDown : forestDownTree d = (incomingCutHalves (forestRerootTree d k.val) v).1) :
    let T := forestRerootTree d k.val
    let u := ComponentPruning.packAngleTree
      (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
    dist (finiteNormalizedContourHeight T) (finiteNormalizedContourHeight u) ≤
      (8 * ((completeSideMass C - 1 : ℕ) : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) := by
  intro T u
  let D := forestDownTree d
  let U := forestUpTree d
  let p := nodeAddress T.1 v
  have hCut := nodeCutCoordinates_decode_lower T.1 .nil v (T.2, WP.V5.BC.emptyCoordinates)
  change treeAfter (decode T.1 T.2) p =
    some (decode (incomingCutHalves T v).1.1 (incomingCutHalves T v).1.2) at hCut
  rw [← hDown] at hCut
  obtain ⟨before,after,hFull,hShort⟩ := contourEdgeVisits_pruneAtOriginalContourAddress hCut
  let B := (finiteContourEdgeVisits D).map (fun q => (p ++ q.1,q.2))
  have hU := (actual_recorded_child_size (N + 1) d hN C U hRecorded).1
  have hForest := forestLeafCount_eq_fullForestTree_size d
  have hTotalNodes := swingLeft_numNodes U.1 D.1
  change (fullForestTree d).1.numNodes = U.1.numNodes + D.1.numNodes at hTotalNodes
  have hS := BinaryTree.numLeaves_eq_numNodes_succ (fullForestTree d).1
  have hU' := BinaryTree.numLeaves_eq_numNodes_succ U.1
  have hD' := BinaryTree.numLeaves_eq_numNodes_succ D.1
  have hPositive := U.1.numLeaves_pos
  have hSide : D.1.numLeaves = completeSideMass C := by omega
  have hLeavesT : T.1.numLeaves = N := by
    change (afterLeafSuccessors (fullForestTree d).1 k.val).numLeaves = N
    rw [afterLeafSuccessors_numLeaves]
    omega
  change finiteContourEdgeVisits T = before ++ B ++ after at hFull
  change contourEdgeVisits (pruneAtOriginalContourAddress (decode T.1 T.2) p) = _ at hShort
  have hPruned : finiteContourEdgeVisits u = before ++ [(p, true), (p, false)] ++ after := by
    change contourEdgeVisits (decode u.1 u.2) = _
    rw [ComponentPruning.decode_pack]
    exact hShort
  have hSizeB : B.length = 4 * D.1.numLeaves - 2 := by
    dsimp only [B]
    rw [List.length_map, finiteContourEdgeVisits_length]
  have hLen : 2 ≤ B.length := by rw [hSizeB]; have := D.1.numLeaves_pos; omega
  have hHead : B.head? = some (p, true) := by
    dsimp only [B]
    rw [List.head?_map]
    change Option.map _ (contourEdgeVisits (decode D.1 D.2)).head? = _
    rw [(contourEdgeVisits_head_last _).1]
    simp only [Option.map_some,List.append_nil]
  have hLengthFull := congrArg List.length hFull
  have hLengthPrune := congrArg List.length hPruned
  simp only [List.length_append,List.length_cons,List.length_nil,finiteContourEdgeVisits_length]
    at hLengthFull hLengthPrune
  have hGap : T.1.numLeaves - u.1.numLeaves = D.1.numLeaves - 1 := by
    have := T.1.numLeaves_pos
    have := u.1.numLeaves_pos
    have := D.1.numLeaves_pos
    omega
  change dist (finiteNormalizedContourHeight T) (finiteNormalizedContourHeight u) ≤ _
  have hEstimate := original_contour_splice_normalized_height_bound T u p before B after
    hFull hPruned hHead hLen
  rwa [hGap,hSide,hLeavesT] at hEstimate

/-- On the exact original contour with the physical root in the recorded
upper child, removing the real side branches costs at most the explicit
normalization-scale height error. The pruned tree uses the same physical root. -/
theorem actual_rerooted_upper_child_contour_height_bound (N : ℕ) (d : FiniteForestSeed)
    (hN : forestLeafCount d = N + 1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, forestUpTree d))
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    let T := forestRerootTree d k.val
    ∃ v : NodeIndex T.1,
      let u := ComponentPruning.packAngleTree
        (pruneAtOriginalContourAddress (decode T.1 T.2) (nodeAddress T.1 v))
      dist (finiteNormalizedContourHeight T) (finiteNormalizedContourHeight u) ≤
        (8 * ((completeSideMass C - 1 : ℕ) : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) := by
  intro T
  obtain ⟨v,_,_,hDown,_⟩ :=
    forestReroot_incoming_black_cut_with_head d k hK hBlack hCells hChildren hStrict
  exact ⟨v,actual_rerooted_upper_child_contour_height_bound_at N d hN C hRecorded k v hDown⟩

/-- The original same-time pruning bound compares the full finite
height to the actual retained ordinary child at the same red leaf. -/
theorem actual_rerooted_upper_child_contour_height_from_child_rank (N : ℕ)
    (d : FiniteForestSeed) (hN : forestLeafCount d = N + 1) (C : CompleteDecoration)
    (hRecorded : jointCode (N + 1) d = Sum.inr (C, forestUpTree d))
    (k : Fin ((fullForestTree d).1.numLeaves + 1)) (hK : k.val < (forestUpTree d).1.numLeaves)
    (hBlack : ¬ RootPortRed d.1) (hCells : BlobPatchCell d.1 d.2.1.1)
    (hChildren : ∀ j : BlackPort d.1,
      StrictAdmissible (Real.pi / 2) (d.2.2 j).1 (d.2.2 j).2)
    (hStrict : StrictAdmissible 0 (forestRerootTree d k.val).1 (forestRerootTree d k.val).2) :
    dist (finiteNormalizedContourHeight (forestRerootTree d k.val))
      (finiteNormalizedContourHeight (physicalLeafReroot (forestUpTree d) (k.val + 1))) ≤
      (8 * ((completeSideMass C - 1 : ℕ) : ℝ) + 4) / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨v,hHead,_,hDown,hUp⟩ :=
    forestReroot_incoming_black_cut_with_head d k hK hBlack hCells hChildren hStrict
  have h := actual_rerooted_upper_child_contour_height_bound_at N d hN C hRecorded k v hDown
  have hh := (actual_rerooted_upper_pruning_is_original_child_reroot_at d k hK v hHead hUp).2
  change physicalLeafReroot (swingFiniteTree (forestUpTree d) finiteEmptyTree) k.val = _ at hh
  rw [physicalLeafReroot_swing_empty] at hh
  rwa [hh]

end WP.V5.Brownian.BC.FiniteForestCoding
