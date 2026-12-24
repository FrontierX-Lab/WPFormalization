import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.Frontier
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! Actual CutPair and uncut-edge connectivity transport on the SAME fixed
skeleton image. This proves a genuine original-geometry inclusion, without
claiming that there are no additional original component vertices. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

theorem actual_restored_half_on_paired (c : CroppedTree) (hc : GoodFrontier c)
    (v w : Vertex (.inl (skeletonCell c))) (j k : Fin 3)
    (hp : Paired (.inl (skeletonCell c)) v j w k) :
    NonobtuseHalf (.inl (restoredCell c)) (restoreGeometricVertex c v) j ↔
      NonobtuseHalf (.inl (skeletonCell c)) v j := by
  obtain ⟨v,rfl⟩ := (vertexIndexEquiv (skeletonCell c)).surjective v
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv (skeletonCell c).1).surjective v
  cases z with
  | inl i => exact restore_cubic_NonobtuseHalf c i j
  | inr i =>
    have hskel : NonobtuseHalf (.inl (skeletonCell c)) (actualLeafVertex (skeletonCell c) i) j := by
      unfold NonobtuseHalf
      rw [show vertexAngles (.inl (skeletonCell c)) (actualLeafVertex (skeletonCell c) i)=none from
        actual_vertexAngles_leaf (skeletonCell c) i]
      trivial
    apply iff_of_true ?_ hskel
    cases i with
    | inl i =>
      change NonobtuseHalf (.inl (restoredCell c))
        (restoreGeometricVertex c (rootVertex _)) j
      rw [restoreGeometricVertex_root]
      trivial
    | inr i =>
      obtain ⟨w,rfl⟩ := (vertexIndexEquiv (skeletonCell c)).surjective w
      have hi := (actual_Paired_indexed (skeletonCell c) _ j _ k).mp hp
      rw [vertexPartition_leaf] at hi
      have hj := indexedPaired_leaf_zero _ (Sum.inr i) w j k hi
      subst j
      exact actual_restored_leaf_half_zero c hc i

theorem actual_CutPair_restore (c : CroppedTree) (hc : GoodFrontier c)
    (v w : Vertex (.inl (skeletonCell c))) (j k : Fin 3) :
    CutPair (.inl (restoredCell c)) (restoreGeometricVertex c v) j (restoreGeometricVertex c w) k ↔
      CutPair (.inl (skeletonCell c)) v j w k := by
  constructor
  · rintro ⟨hp,hv,hw⟩
    have hs := (actual_Paired_restore c v w j k).mp hp
    exact ⟨hs,(actual_restored_half_on_paired c hc v w j k hs).mp hv,
      (actual_restored_half_on_paired c hc w v k j hs.symm).mp hw⟩
  · rintro ⟨hp,hv,hw⟩
    exact ⟨(actual_Paired_restore c v w j k).mpr hp,
      (actual_restored_half_on_paired c hc v w j k hp).mpr hv,
      (actual_restored_half_on_paired c hc w v k j hp.symm).mpr hw⟩

theorem actual_NoncutNeighbours_restore (c : CroppedTree) (hc : GoodFrontier c)
    (v w : Vertex (.inl (skeletonCell c))) :
    NoncutNeighbours (.inl (restoredCell c)) (restoreGeometricVertex c v) (restoreGeometricVertex c w) ↔
      NoncutNeighbours (.inl (skeletonCell c)) v w := by
  constructor
  · rintro ⟨j,k,hp,hn⟩
    have hs := (actual_Paired_restore c v w j k).mp hp
    refine ⟨j,k,hs,?_⟩
    intro hh
    exact hn ((actual_CutPair_restore c hc v w j k).mpr ⟨hs,hh⟩).2
  · rintro ⟨j,k,hp,hn⟩
    have hs := (actual_Paired_restore c v w j k).mpr hp
    refine ⟨j,k,hs,?_⟩
    intro hh
    exact hn ((actual_CutPair_restore c hc v w j k).mp ⟨hs,hh⟩).2

theorem restore_uncut_connectivity (c : CroppedTree) (hc : GoodFrontier c)
    (v w : Vertex (.inl (skeletonCell c)))
    (h : Relation.EqvGen (NoncutNeighbours (.inl (skeletonCell c))) v w) :
    Relation.EqvGen (NoncutNeighbours (.inl (restoredCell c)))
      (restoreGeometricVertex c v) (restoreGeometricVertex c w) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ ((actual_NoncutNeighbours_restore c hc a b).mpr h)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b h ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b d hab hbd ihab ihbd => exact Relation.EqvGen.trans _ _ _ ihab ihbd

theorem restore_blob_equality (c : CroppedTree) (hc : GoodFrontier c)
    (v w : Vertex (.inl (skeletonCell c)))
    (h : blobProjection (.inl (skeletonCell c)) v=blobProjection (.inl (skeletonCell c)) w) :
    blobProjection (.inl (restoredCell c)) (restoreGeometricVertex c v)=
      blobProjection (.inl (restoredCell c)) (restoreGeometricVertex c w) :=
  (blobProjection_eq_iff _ _ _).mpr (restore_uncut_connectivity c hc v w ((blobProjection_eq_iff _ _ _).mp h))

end WP.V5.Brownian.BC.ComponentOriginal
