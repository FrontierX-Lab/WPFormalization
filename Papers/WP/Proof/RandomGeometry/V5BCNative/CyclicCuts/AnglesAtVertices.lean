import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.Vertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions

/-! Relate actual cubic coordinate entries to the SAME geometry vertexAngles
through its literal address/trace, without an angle observable interface. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def cubicAngles : (s : Shape) → Coordinates s → CubicIndex s → ℝ × ℝ :=
  BinaryTree.rec (fun _ => Empty.elim)
    (fun _ l r L R x => Sum.elim (fun _ => firstAngles l r x)
      (Sum.elim (fun i => L (leftCoordinates l r x) i)
        (fun i => R (rightCoordinates l r x) i)))

theorem treeAfter_cubic (s : Shape) : ∀ (x : Coordinates s) (i : CubicIndex s),
    (treeAfter (decode s x) (nodeAddress s (embedCubicNode s i))).bind treeRootAngles =
      some (cubicAngles s x i) := by
  induction s with
  | nil => intro x i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro x i
    rcases i with _ | (i | i)
    · rfl
    · change (treeAfter (decode l (leftCoordinates l r x))
        (nodeAddress l (embedCubicNode l i))).bind treeRootAngles =
          some (cubicAngles l (leftCoordinates l r x) i)
      exact hl _ i
    · change (treeAfter (decode r (rightCoordinates l r x))
        (nodeAddress r (embedCubicNode r i))).bind treeRootAngles =
          some (cubicAngles r (rightCoordinates l r x) i)
      exact hr _ i

theorem nodePartition_cubic (s : Shape) : ∀ i : CubicIndex s,
    (nodePartition s).symm (Sum.inl i) = embedCubicNode s i := by
  induction s with
  | nil => intro i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with _ | (i | i)
    · rfl
    · change Sum.inr (Sum.inl ((nodePartition l).symm (Sum.inl i))) =
        Sum.inr (Sum.inl (embedCubicNode l i))
      exact congrArg (fun n : NodeIndex l => (Sum.inr (Sum.inl n) : NodeIndex (.node () l r))) (hl i)
    · change Sum.inr (Sum.inr ((nodePartition r).symm (Sum.inl i))) =
        Sum.inr (Sum.inr (embedCubicNode r i))
      exact congrArg (fun n : NodeIndex r => (Sum.inr (Sum.inr n) : NodeIndex (.node () l r))) (hr i)

theorem vertexPartition_cubic (s : Shape) (i : CubicIndex s) :
    vertexPartitionEquiv s (Sum.inl i) = Sum.inr (embedCubicNode s i) := by
  simp [vertexPartitionEquiv,rootPartitionShuffle,nodePartition_cubic]

theorem actual_vertexAngles_cubic (t : FiniteTree) (i : CubicIndex t.1) :
    vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (Sum.inl i))) =
      some (cubicAngles t.1 t.2 i) := by
  rw [vertexPartition_cubic]
  change (trace (.inl t) (nodeAddress t.1 (embedCubicNode t.1 i))).bind
    (fun q => nodeAngles (.inl t) q.1) = _
  rw [nodeAngles_projectTraceTree,projectTraceTree_trace]
  exact treeAfter_cubic t.1 t.2 i

end WP.V5.Brownian.BC.CyclicReroot
