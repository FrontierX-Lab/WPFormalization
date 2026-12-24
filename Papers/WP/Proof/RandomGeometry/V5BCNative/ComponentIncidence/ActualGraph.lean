import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentIncidence.Embedding
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The embedding preserves and reflects the ORIGINAL graph on its image.
Outside descendants may contain further vertices/edges; no surjectivity or
component equality is inferred from this induced-subgraph statement. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentIncidence
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch

theorem indexedDirected_restore (c : CroppedTree) (v w : VertexIndex (skeletonCell c).1) (j k : Fin 3) :
    indexedDirected (restoredCell c).1 (restoreVertex c v) j (restoreVertex c w) k ↔
      indexedDirected (skeletonCell c).1 v j w k := by
  simp only [indexedDirected,restoreVertex_address]

theorem indexedPaired_restore (c : CroppedTree) (v w : VertexIndex (skeletonCell c).1) (j k : Fin 3) :
    indexedPaired (restoredCell c).1 (restoreVertex c v) j (restoreVertex c w) k ↔
      indexedPaired (skeletonCell c).1 v j w k :=
  or_congr (indexedDirected_restore c v w j k) (indexedDirected_restore c w v k j)

def restoreGeometricVertex (c : CroppedTree) : Vertex (.inl (skeletonCell c)) → Vertex (.inl (restoredCell c)) :=
  fun v => vertexIndexEquiv (restoredCell c) (restoreVertex c ((vertexIndexEquiv (skeletonCell c)).symm v))

theorem restoreGeometricVertex_injective (c : CroppedTree) : Function.Injective (restoreGeometricVertex c) :=
  (vertexIndexEquiv (restoredCell c)).injective.comp
    ((restoreVertex_injective c).comp (vertexIndexEquiv (skeletonCell c)).symm.injective)

theorem restoreGeometricVertex_val (c : CroppedTree) (v : Vertex (.inl (skeletonCell c))) :
    (restoreGeometricVertex c v).val=v.val := by
  obtain ⟨i,rfl⟩ := (vertexIndexEquiv (skeletonCell c)).surjective v
  change (vertexIndexEquiv (restoredCell c)
    (restoreVertex c ((vertexIndexEquiv (skeletonCell c)).symm (vertexIndexEquiv (skeletonCell c) i)))).val= _
  rw [Equiv.symm_apply_apply,actual_vertexIndex_val,restoreVertex_address]
  exact (actual_vertexIndex_val (skeletonCell c) i).symm

theorem actual_AdjacentSides_restore (c : CroppedTree) (v w : Vertex (.inl (skeletonCell c))) (j k : Fin 3) :
    AdjacentSides (.inl (restoredCell c)) (restoreGeometricVertex c v) j (restoreGeometricVertex c w) k ↔
      AdjacentSides (.inl (skeletonCell c)) v j w k := by
  simp only [AdjacentSides,restoreGeometricVertex_val]

theorem actual_Paired_restore (c : CroppedTree) (v w : Vertex (.inl (skeletonCell c))) (j k : Fin 3) :
    Paired (.inl (restoredCell c)) (restoreGeometricVertex c v) j (restoreGeometricVertex c w) k ↔
      Paired (.inl (skeletonCell c)) v j w k :=
  or_congr (actual_AdjacentSides_restore c v w j k) (actual_AdjacentSides_restore c w v k j)

end WP.V5.Brownian.BC.ComponentIncidence
