import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalCubic

/-! Global nonobtuse-side compatibility on all SAME actual finite vertices,
including implicit incoming and actual folded leaves. Adjacency is separate. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem treeAfter_leaf (s : Shape) : ∀ (x : Coordinates s) (i : LeafNodeIndex s),
    (treeAfter (decode s x) (nodeAddress s (embedLeafNode s i))).bind treeRootAngles = none := by
  induction s with
  | nil => intro x i; rfl
  | node u l r hl hr =>
    cases u
    intro x i
    rcases i with i | i
    · change (treeAfter (decode l (leftCoordinates l r x))
        (nodeAddress l (embedLeafNode l i))).bind treeRootAngles = none
      exact hl _ i
    · change (treeAfter (decode r (rightCoordinates l r x))
        (nodeAddress r (embedLeafNode r i))).bind treeRootAngles = none
      exact hr _ i

theorem nodePartition_leaf (s : Shape) : ∀ i : LeafNodeIndex s,
    (nodePartition s).symm (Sum.inr i) = embedLeafNode s i := by
  induction s with
  | nil => intro i; rfl
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with i | i
    · change Sum.inr (Sum.inl ((nodePartition l).symm (Sum.inr i))) =
        Sum.inr (Sum.inl (embedLeafNode l i))
      exact congrArg (fun n : NodeIndex l => (Sum.inr (Sum.inl n) : NodeIndex (.node () l r))) (hl i)
    · change Sum.inr (Sum.inr ((nodePartition r).symm (Sum.inr i))) =
        Sum.inr (Sum.inr (embedLeafNode r i))
      exact congrArg (fun n : NodeIndex r => (Sum.inr (Sum.inr n) : NodeIndex (.node () l r))) (hr i)

theorem vertexPartition_leaf (s : Shape) (i : LeafIndex s) :
    vertexPartitionEquiv s (Sum.inr i) = embedLeaf s i := by
  cases i with
  | inl u => rfl
  | inr i =>
    change Sum.inr ((nodePartition s).symm (Sum.inr i)) = Sum.inr (embedLeafNode s i)
    exact congrArg Sum.inr (nodePartition_leaf s i)

theorem actual_vertexAngles_leaf (t : FiniteTree) (i : LeafIndex t.1) :
    vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inr i))) = none := by
  rw [vertexPartition_leaf]
  cases i with
  | inl u => rfl
  | inr i =>
    change (trace (.inl t) (nodeAddress t.1 (embedLeafNode t.1 i))).bind
      (fun q => nodeAngles (.inl t) q.1) = none
    rw [nodeAngles_projectTraceTree,projectTraceTree_trace]
    exact treeAfter_leaf t.1 t.2 i

def actualLeafVertex (t : FiniteTree) (i : LeafIndex t.1) : Vertex (.inl t) :=
  vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inr i))

theorem successorGeometricVertex_leaf (t : FiniteTree) (i : LeafIndex t.1) :
    successorGeometricVertexEquiv t (actualLeafVertex t i) =
      actualLeafVertex (successorFiniteTree t) (successorLeafEquiv t.1 i) := by
  change successorGeometricVertexEquiv t
    (vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inr i))) = _
  calc
    _ = vertexIndexEquiv (successorFiniteTree t)
        (successorVertexIndexEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inr i))) :=
      congrArg (fun idx : VertexIndex t.1 =>
        vertexIndexEquiv (successorFiniteTree t) (successorVertexIndexEquiv t.1 idx))
          ((vertexIndexEquiv t).symm_apply_apply (vertexPartitionEquiv t.1 (Sum.inr i)))
    _ = _ := congrArg (fun z : CubicIndex t.1 ⊕ LeafIndex t.1 =>
      vertexIndexEquiv (successorFiniteTree t) (vertexPartitionEquiv (successorShape t.1)
        ((Equiv.sumCongr (successorCubicEquiv t.1) (successorLeafEquiv t.1)) z)))
          ((vertexPartitionEquiv t.1).symm_apply_apply (Sum.inr i))

theorem actual_successor_leaf_NonobtuseHalf (t : FiniteTree) (i : LeafIndex t.1) (j : Fin 3) :
    NonobtuseHalf (.inl (successorFiniteTree t))
      (successorGeometricVertexEquiv t (actualLeafVertex t i))
      (successorPortEquiv t.1 (vertexPartitionEquiv t.1 (Sum.inr i)) j) ↔
        NonobtuseHalf (.inl t) (actualLeafVertex t i) j := by
  rw [successorGeometricVertex_leaf]
  have hnew : vertexAngles (.inl (successorFiniteTree t))
      (actualLeafVertex (successorFiniteTree t) (successorLeafEquiv t.1 i)) = none :=
    actual_vertexAngles_leaf (successorFiniteTree t) (successorLeafEquiv t.1 i)
  have hold : vertexAngles (.inl t) (actualLeafVertex t i) = none := actual_vertexAngles_leaf t i
  simp only [NonobtuseHalf,hnew,hold]

theorem actual_successor_NonobtuseHalf (t : FiniteTree) (θ : ℝ)
    (ht : StrictAdmissible θ t.1 t.2) (v : Vertex (.inl t)) (j : Fin 3) :
    NonobtuseHalf (.inl (successorFiniteTree t)) (successorGeometricVertexEquiv t v)
      (successorPortEquiv t.1 ((vertexIndexEquiv t).symm v) j) ↔ NonobtuseHalf (.inl t) v j := by
  obtain ⟨idx,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv t.1).surjective idx
  rw [Equiv.symm_apply_apply]
  cases z with
  | inl i => exact actual_successor_cubic_NonobtuseHalf t θ ht i j
  | inr i => exact actual_successor_leaf_NonobtuseHalf t i j

end WP.V5.Brownian.BC.CyclicReroot
