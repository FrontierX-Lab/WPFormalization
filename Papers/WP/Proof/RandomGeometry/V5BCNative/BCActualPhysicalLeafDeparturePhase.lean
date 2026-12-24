import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourCyclicReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLeafRankClock

/-! The selected original nonroot leaf is reached and departed at the
same true physical grid corner, with its ordered leaf clock estimate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry

/-- Each actual nonroot red leaf gives the starting visit for its own
angular reroot, and the departure corner has the true leaf rank clock. -/
theorem actualNonrootLeaf_departure_phase (t : FiniteTree) (i : LeafNodeIndex t.1) :
    let p := nodeAddress t.1 (embedLeafNode t.1 i)
    let k := leafOrder t.1 (.inr i)
    ∃ r : PhysicalContourRank t,
      physicalContourVisit t r = (p,false) ∧
      afterLeafSuccessorsVertices t.1 k.val (physicalContourIndexedDart t r).1 = .inl () ∧
      |(r.val : ℝ) / (finiteContourEdgeVisits t).length -
        ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
        ((p.length : ℝ) + 3) / (finiteContourEdgeVisits t).length := by
  intro p k
  obtain ⟨j,hAt,hTime⟩ := actualNonrootLeaf_contour_entry_near_planar_rank t i
  have hLeaf : treeAfter (decode t.1 t.2) p = some .nil := treeAfter_decode_embedLeafNode _ _ _
  let C := finiteContourEdgeVisits t
  obtain ⟨pre,post,hBlock,_⟩ := contourEdgeVisits_subtree_block hLeaf
  change C = pre ++ [(p ++ [],true),(p ++ [],false)] ++ post at hBlock
  simp only [List.append_nil] at hBlock
  have hEntry? : C[pre.length]? = some (p,true) := by
    rw [hBlock,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hExit? : C[pre.length+1]? = some (p,false) := by
    rw [hBlock,List.append_assoc,List.getElem?_append_right (Nat.le_succ _)]
    simp
  obtain ⟨hEntry,hEntryVal⟩ := List.getElem?_eq_some_iff.mp hEntry?
  obtain ⟨hLeave,hLeaveVal⟩ := List.getElem?_eq_some_iff.mp hExit?
  have hN : C.Nodup := contourEdgeVisits_nodup _
  have hj := hN.idxOf_getElem j.val j.isLt
  change C.idxOf (C.get j) = j.val at hj
  have hn := hN.idxOf_getElem pre.length hEntry
  rw [hAt] at hj
  rw [hEntryVal] at hn
  have hEntryIndex : pre.length = j.val := hn.symm.trans hj
  let r : PhysicalContourRank t := ⟨pre.length+1,hLeave⟩
  have hExit : physicalContourVisit t r = (p,false) := hLeaveVal
  have hR : r.val = j.val + 1 := congrArg (· + 1) hEntryIndex
  have hV : (physicalContourIndexedDart t r).1 = vertexPartitionEquiv t.1 (.inr (.inr i)) := by
    change (vertexIndexEquiv t).symm (physicalContourStartVertex t r) = _
    apply (vertexIndexEquiv t).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [actual_vertexIndex_val,vertexPartition_leaf]
    change contourVisitStart (physicalContourVisit t r) = some p
    rw [hExit]
    rfl
  refine ⟨r,hExit,?_,?_⟩
  · rw [hV]
    exact (afterLeafSuccessorsVertices_at_incoming_iff t.1 k (.inr i)).mpr rfl
  · rw [hR,Nat.cast_succ]
    exact hTime

end WP.V5.Brownian.BC
