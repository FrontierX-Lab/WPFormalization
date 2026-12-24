import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.OriginalRange
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Every physical patch vertex has exactly its ORIGINAL angle/leaf type.
This is not a global lambda-gauge, metric-isometry or area theorem. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentColors
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts ComponentOriginal

theorem castFiniteVertex_angles {s t : FiniteTree} (h : s=t) (v : Vertex (.inl s)) :
    vertexAngles (.inl t) (castFiniteVertex h v)=vertexAngles (.inl s) v := by cases h; rfl

theorem actual_restored_interior_angles (c : CroppedTree) (b : Bool)
    (hc : retainedRedLeaves c≤1) (hin : b=true → retainedRedLeaves c=0)
    (v : VertexIndex (skeletonCell c).1) (hv : IsInterior (candidatePatch c b) v) :
    vertexAngles (.inl (restoredCell c))
      (restoreGeometricVertex c (vertexIndexEquiv (skeletonCell c) v))=
      vertexAngles (.inl (skeletonCell c)) (vertexIndexEquiv (skeletonCell c) v) := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv (skeletonCell c).1).surjective v
  cases z with
  | inl i => exact restore_cubic_vertexAngles c i
  | inr i =>
    have hs : vertexAngles (.inl (skeletonCell c)) (actualLeafVertex (skeletonCell c) i)=none :=
      actual_vertexAngles_leaf (skeletonCell c) i
    apply Eq.trans ?_ hs.symm
    cases i with
    | inl i =>
      cases i
      change vertexAngles (.inl (restoredCell c)) (restoreGeometricVertex c (rootVertex _))=none
      rw [restoreGeometricVertex_root]
      rfl
    | inr i =>
      have hp := (candidate_Interior_iff c b hc hin _).mp hv
      rw [vertexPartition_leaf] at hp
      have hr : redLeafAt c i := (physicalNode_leaf_iff c i).mp hp
      exact restored_redLeaf_is_actual_leaf c i hr

theorem original_interior_vertexAngles (t : AngleTree) (ht : allPositive t)
    (v : VertexIndex (skeletonCell (crop t)).1) (hv : IsInterior (rootHeadPatch t) v) :
    vertexAngles (.inl (packAngleTree t))
      (originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) v))=
      vertexAngles (.inl (skeletonCell (crop t))) (vertexIndexEquiv (skeletonCell (crop t)) v) :=
  (castFiniteVertex_angles (restored_crop_cell t) _).trans
    (actual_restored_interior_angles (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
      (rootHead_no_second_red t ht) v hv)

theorem originalInteriorMap_angles (t : AngleTree) (ht : allPositive t) (i : InteriorIndex (rootHeadPatch t)) :
    vertexAngles (.inl (packAngleTree t)) (originalInteriorMap t i)=
      vertexAngles (.inl (skeletonCell (crop t)))
        (interiorGeometricVertex (rootHeadPatch t) (rootHeadAngles t) i) :=
  original_interior_vertexAngles t ht (interiorEmbedding (rootHeadPatch t) i) ⟨i,rfl⟩

theorem originalInteriorMap_notLeaf_cubic (t : AngleTree) (ht : allPositive t) (i : CubicIndex (rootHeadPatch t).shape) :
    ¬IsLeaf (.inl (packAngleTree t)) (originalInteriorMap t (Sum.inl i)) := by
  have ha := (originalInteriorMap_angles t ht (Sum.inl i)).trans
    (actual_vertexAngles_cubic (skeletonCell (crop t)) i)
  intro hf
  rw [IsLeaf,ha] at hf
  cases hf

theorem originalInteriorMap_leaf_red (t : AngleTree) (ht : allPositive t) (i : RedPiece (rootHeadPatch t)) :
    IsLeaf (.inl (packAngleTree t)) (originalInteriorMap t (Sum.inr i)) :=
  (originalInteriorMap_angles t ht (Sum.inr i)).trans
    (actual_vertexAngles_leaf (skeletonCell (crop t)) (redPieceLeaf (rootHeadPatch t) i))

end WP.V5.Brownian.BC.ComponentColors
