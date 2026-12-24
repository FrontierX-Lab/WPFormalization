import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalEntryClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicIncidence.NodeClauses

/-! The actual nonroot leaf's planar rank reads exactly the number of
physical leaves preceding its own contour entry. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Reading the actual address of a true finite nonroot leaf returns the
literal nil subtree. -/
theorem treeAfter_decode_embedLeafNode (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s) :
    treeAfter (decode s x) (nodeAddress s (embedLeafNode s i)) = some .nil := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with i | i
    · exact hl (leftCoordinates l r x) i
    · exact hr (rightCoordinates l r x) i

/-- The original cyclic-order nonroot rank agrees with the physical
prefix count along the exact binary address of the same leaf. -/
theorem contourLeafPrefixCount_decode_embedLeafNode (s : Shape) (x : Coordinates s)
    (i : LeafNodeIndex s) :
    contourLeafPrefixCount (decode s x) (nodeAddress s (embedLeafNode s i)) =
      (leafNodeOrder s i).val := by
  induction s with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    rcases i with i | i
    · change contourLeafPrefixCount (decode l (leftCoordinates l r x))
        (nodeAddress l (embedLeafNode l i)) = (leafNodeOrder l i).val
      exact hl _ _
    · change (decode l (leftCoordinates l r x)).numLeaves +
        contourLeafPrefixCount (decode r (rightCoordinates l r x))
          (nodeAddress r (embedLeafNode r i)) = l.numLeaves + (leafNodeOrder r i).val
      exact congrArg₂ (· + ·)
        ((congrArg _ (FirstCut.native_decode_legacy l (leftCoordinates l r x))).trans
          (WP.V5.BC.decode_numLeaves l (leftCoordinates l r x)))
        (hr (rightCoordinates l r x) (show LeafNodeIndex r from i))

/-- A genuine leaf's physical contour time is within the explicit mesh
bound of its own nonroot rank divided by the number of nonroot leaves. -/
theorem actualNonrootLeaf_contour_entry_near_planar_rank (t : FiniteTree) (i : LeafNodeIndex t.1) :
    let p := nodeAddress t.1 (embedLeafNode t.1 i)
    ∃ j : Fin (finiteContourEdgeVisits t).length,
      (finiteContourEdgeVisits t).get j = (p, true) ∧
      |((j.val : ℝ) + 1) / (finiteContourEdgeVisits t).length -
        ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
        ((p.length : ℝ) + 3) / (finiteContourEdgeVisits t).length := by
  intro p
  let T := decode t.1 t.2
  have hLeaf : treeAfter T p = some .nil := treeAfter_decode_embedLeafNode _ _ _
  have hValid : (treeAfter T p).isSome := by simp [hLeaf]
  obtain ⟨hj, hAt⟩ := List.getElem?_eq_some_iff.mp
    (contourEdgeVisits_getElem?_entryIndex T p hValid)
  let j : Fin (contourEdgeVisits T).length := ⟨contourEntryIndex T p, hj⟩
  have ht := contourEdgeVisits_entry_time_near_leaf_proportion T p j hAt
  change |((j.val : ℝ) + 1) / (contourEdgeVisits T).length -
    (contourLeafPrefixCount (decode t.1 t.2) p : ℝ) / (decode t.1 t.2).numLeaves| ≤ _ at ht
  rw [contourLeafPrefixCount_decode_embedLeafNode, FirstCut.native_decode_legacy,
    WP.V5.BC.decode_numLeaves] at ht
  exact ⟨j, hAt, ht⟩

end WP.V5.Brownian.BC
