import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.CutTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.InteriorComponent
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! A candidate physical vertex belongs to the SAME original head blob,
not merely a blob of the pruned skeleton. The original complete tree is
recovered by the proved literal restoration equality. The reverse inclusion
and the global marked forest-law identification remain separate targets. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

def castFiniteVertex {s t : FiniteTree} (h : s=t) : Vertex (.inl s) ≃ Vertex (.inl t) :=
  Equiv.cast (congrArg (fun u : FiniteTree => Vertex (.inl u)) h)

theorem castFiniteVertex_val {s t : FiniteTree} (h : s=t) (v : Vertex (.inl s)) :
    (castFiniteVertex h v).val=v.val := by cases h; rfl

theorem castFinite_blobEquality {s t : FiniteTree} (h : s=t) (v w : Vertex (.inl s)) :
    blobProjection (.inl s) v=blobProjection (.inl s) w ↔
      blobProjection (.inl t) (castFiniteVertex h v)=blobProjection (.inl t) (castFiniteVertex h w) := by
  cases h
  rfl

def originalVertex (t : AngleTree) (v : Vertex (.inl (skeletonCell (crop t)))) : Vertex (.inl (packAngleTree t)) :=
  castFiniteVertex (restored_crop_cell t) (restoreGeometricVertex (crop t) v)

theorem originalVertex_val (t : AngleTree) (v : Vertex (.inl (skeletonCell (crop t)))) :
    (originalVertex t v).val=v.val :=
  (castFiniteVertex_val _ _).trans (restoreGeometricVertex_val (crop t) v)

theorem originalVertex_head (t : AngleTree) :
    originalVertex t (vertexIndexEquiv (skeletonCell (crop t))
      (Sum.inr (nodeRootIndex (skeletonCell (crop t)).1)))=headVertex t := by
  apply Subtype.ext
  rw [originalVertex_val,actual_vertexIndex_val]
  change some (nodeAddress (skeletonCell (crop t)).1 (nodeRootIndex (skeletonCell (crop t)).1))=some []
  rw [nodeRoot_address]

theorem rootHead_original_blob_inclusion (t : AngleTree) (ht : allPositive t)
    (v : VertexIndex (skeletonCell (crop t)).1) (hv : IsInterior (rootHeadPatch t) v) :
    blobProjection (.inl (packAngleTree t))
      (originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) v))=
        blobProjection (.inl (packAngleTree t)) (headVertex t) := by
  have h0 : IsInterior (rootHeadPatch t)
      (Sum.inr (nodeRootIndex (skeletonCell (crop t)).1)) :=
    (candidate_Interior_iff (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
      (rootHead_no_second_red t ht) _).mpr (physicalNode_crop_root t)
  have hs := patch_all_interior_same_blob (rootHeadPatch t) (rootHeadAngles t)
    (rootHead_PatchCutRules t ht) _ h0 v hv
  have ho := restore_blob_equality (crop t) (goodFrontier_crop t ht) _ _ hs
  have hf := (castFinite_blobEquality (restored_crop_cell t) _ _).mp ho
  change blobProjection (.inl (packAngleTree t))
    (originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) v))=
      blobProjection (.inl (packAngleTree t))
        (originalVertex t (vertexIndexEquiv (skeletonCell (crop t))
          (Sum.inr (nodeRootIndex (skeletonCell (crop t)).1)))) at hf
  rw [originalVertex_head] at hf
  exact hf

end WP.V5.Brownian.BC.ComponentOriginal
