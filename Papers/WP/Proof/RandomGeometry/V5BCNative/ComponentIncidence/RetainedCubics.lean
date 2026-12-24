import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentIncidence.ActualGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Each retained cubic maps to the SAME original cubic and its SAME pair
of angles. Black boundary stubs have no cubic index and are never assigned
an extra physical triangle by this map. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentIncidence
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch

def restoreCubic : (c : CroppedTree) → CubicIndex (skeletonCell c).1 → CubicIndex (restoredCell c).1 :=
  CroppedTree.rec Empty.elim (fun _ => Empty.elim)
    (fun _ _ _ L R => Sum.elim Sum.inl
      (Sum.elim (fun i => Sum.inr (Sum.inl (L i))) (fun i => Sum.inr (Sum.inr (R i)))))

theorem restoreCubic_node (c : CroppedTree) : ∀ i,
    restoreNode c (embedCubicNode (skeletonCell c).1 i)=
      embedCubicNode (restoredCell c).1 (restoreCubic c i) := by
  induction c with
  | redLeaf => intro i; exact Empty.elim i
  | blackLeaf t => intro i; exact Empty.elim i
  | cubic ab l r hl hr =>
    intro i
    rcases i with _ | (i | i)
    · rfl
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (hl i)
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (hr i)

theorem pack_cubicAngles_head (ab : ℝ×ℝ) (l r : AngleTree) :
    cubicAngles (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2 (Sum.inl ())=ab :=
  packed_first _ _ _ _ _

theorem pack_cubicAngles_left (ab : ℝ×ℝ) (l r : AngleTree) (i : CubicIndex (packAngleTree l).1) :
    cubicAngles (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2 (Sum.inr (Sum.inl i))=
      cubicAngles (packAngleTree l).1 (packAngleTree l).2 i := by
  change cubicAngles (packAngleTree l).1
    (leftCoordinates (packAngleTree l).1 (packAngleTree r).1
      ((WP.V5.BC.splitBranch (packAngleTree l).1 (packAngleTree r).1).symm
        (ab,(packAngleTree l).2,(packAngleTree r).2))) i= _
  rw [packed_left]

theorem pack_cubicAngles_right (ab : ℝ×ℝ) (l r : AngleTree) (i : CubicIndex (packAngleTree r).1) :
    cubicAngles (packAngleTree (.node ab l r)).1 (packAngleTree (.node ab l r)).2 (Sum.inr (Sum.inr i))=
      cubicAngles (packAngleTree r).1 (packAngleTree r).2 i := by
  change cubicAngles (packAngleTree r).1
    (rightCoordinates (packAngleTree l).1 (packAngleTree r).1
      ((WP.V5.BC.splitBranch (packAngleTree l).1 (packAngleTree r).1).symm
        (ab,(packAngleTree l).2,(packAngleTree r).2))) i= _
  rw [packed_right]

theorem restoreCubic_angles (c : CroppedTree) : ∀ i,
    cubicAngles (restoredCell c).1 (restoredCell c).2 (restoreCubic c i)=
      cubicAngles (skeletonCell c).1 (skeletonCell c).2 i := by
  induction c with
  | redLeaf => intro i; exact Empty.elim i
  | blackLeaf t => intro i; exact Empty.elim i
  | cubic ab l r hl hr =>
    intro i
    rcases i with u | (i | i)
    · cases u
      exact (pack_cubicAngles_head ab (restore l) (restore r)).trans
        (pack_cubicAngles_head ab (skeleton l) (skeleton r)).symm
    · exact (pack_cubicAngles_left ab (restore l) (restore r) (restoreCubic l i)).trans
        ((hl i).trans (pack_cubicAngles_left ab (skeleton l) (skeleton r) i).symm)
    · exact (pack_cubicAngles_right ab (restore l) (restore r) (restoreCubic r i)).trans
        ((hr i).trans (pack_cubicAngles_right ab (skeleton l) (skeleton r) i).symm)

theorem restoreGeometricVertex_cubic (c : CroppedTree) (i : CubicIndex (skeletonCell c).1) :
    restoreGeometricVertex c (vertexIndexEquiv (skeletonCell c)
      (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i)))=
      vertexIndexEquiv (restoredCell c) (vertexPartitionEquiv (restoredCell c).1 (Sum.inl (restoreCubic c i))) := by
  change vertexIndexEquiv (restoredCell c) (restoreVertex c
    ((vertexIndexEquiv (skeletonCell c)).symm
      (vertexIndexEquiv (skeletonCell c) (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i)))))= _
  rw [Equiv.symm_apply_apply,vertexPartition_cubic,vertexPartition_cubic]
  exact congrArg (fun z => vertexIndexEquiv (restoredCell c) (Sum.inr z)) (restoreCubic_node c i)

theorem restore_cubic_vertexAngles (c : CroppedTree) (i : CubicIndex (skeletonCell c).1) :
    vertexAngles (.inl (restoredCell c))
      (restoreGeometricVertex c (vertexIndexEquiv (skeletonCell c)
        (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i))))=
      vertexAngles (.inl (skeletonCell c)) (vertexIndexEquiv (skeletonCell c)
        (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i))) := by
  rw [restoreGeometricVertex_cubic,actual_vertexAngles_cubic,actual_vertexAngles_cubic,restoreCubic_angles]

theorem restore_cubic_NonobtuseHalf (c : CroppedTree) (i : CubicIndex (skeletonCell c).1) (j : Fin 3) :
    NonobtuseHalf (.inl (restoredCell c))
      (restoreGeometricVertex c (vertexIndexEquiv (skeletonCell c)
        (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i)))) j ↔
      NonobtuseHalf (.inl (skeletonCell c)) (vertexIndexEquiv (skeletonCell c)
        (vertexPartitionEquiv (skeletonCell c).1 (Sum.inl i))) j := by
  have hA := actual_vertexAngles_cubic (restoredCell c) (restoreCubic c i)
  have hB := actual_vertexAngles_cubic (skeletonCell c) i
  rw [restoreCubic_angles] at hA
  rw [restoreGeometricVertex_cubic]
  exact (actual_NonobtuseHalf_head _ _ _ hA j).trans (actual_NonobtuseHalf_head _ _ _ hB j).symm

end WP.V5.Brownian.BC.ComponentIncidence
