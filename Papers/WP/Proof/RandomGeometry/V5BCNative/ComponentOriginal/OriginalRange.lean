import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.RepresentedAddress
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The retained physical image is exactly the ORIGINAL quotient head blob.
This is a finite actual-object statement, not a new statistical law field. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

theorem originalVertex_injective (t : AngleTree) : Function.Injective (originalVertex t) :=
  (castFiniteVertex (restored_crop_cell t)).injective.comp (restoreGeometricVertex_injective (crop t))

theorem originalVertex_index_val (t : AngleTree) (j : VertexIndex (skeletonCell (crop t)).1) :
    (originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) j)).val=
      vertexAddress (skeletonCell (crop t)).1 j :=
  (originalVertex_val t _).trans (actual_vertexIndex_val _ j)

theorem originalVertex_index_eq_iff (t : AngleTree) (j : VertexIndex (skeletonCell (crop t)).1)
    (i : VertexIndex (packAngleTree t).1) :
    originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) j)=vertexIndexEquiv (packAngleTree t) i ↔
      vertexAddress (skeletonCell (crop t)).1 j=vertexAddress (packAngleTree t).1 i := by
  constructor
  · intro h
    exact (originalVertex_index_val t j).symm.trans
      ((congrArg Subtype.val h).trans (actual_vertexIndex_val _ i))
  · intro h
    apply Subtype.ext
    exact (originalVertex_index_val t j).trans (h.trans (actual_vertexIndex_val _ i).symm)

theorem retainedOriginal_iff_image (t : AngleTree) (ht : allPositive t)
    (i : VertexIndex (packAngleTree t).1) :
    retainedOriginalVertex t i ↔ ∃ j : VertexIndex (skeletonCell (crop t)).1,
      IsInterior (rootHeadPatch t) j ∧
        originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) j)=vertexIndexEquiv (packAngleTree t) i := by
  have hI (j : VertexIndex (skeletonCell (crop t)).1) :=
    candidate_Interior_iff (crop t) (rootHeadIncomingRed t) (crop_red_bound t ht).1
      (rootHead_no_second_red t ht) j
  constructor
  · intro hi
    cases i with
    | inl i =>
      refine ⟨Sum.inl (),(hI _).mpr hi,?_⟩
      exact (originalVertex_index_eq_iff t _ _).mpr rfl
    | inr i =>
      obtain ⟨j,hj,haddr⟩ := (representedAddress_crop_iff t i).mpr hi
      refine ⟨Sum.inr j,(hI _).mpr hj,?_⟩
      exact (originalVertex_index_eq_iff t _ _).mpr (congrArg some haddr)
  · rintro ⟨j,hj,he⟩
    have hp := (hI j).mp hj
    have ha := (originalVertex_index_eq_iff t j i).mp he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hp
      | inr j => cases ha
    | inr i =>
      cases j with
      | inl j => cases ha
      | inr j => exact (representedAddress_crop_iff t i).mp ⟨j,hp,Option.some.inj ha⟩

theorem rootHead_original_blob_iff_image (t : AngleTree) (ht : allPositive t)
    (v : Vertex (.inl (packAngleTree t))) :
    blobProjection (.inl (packAngleTree t)) v=blobProjection (.inl (packAngleTree t)) (headVertex t) ↔
      ∃ j : VertexIndex (skeletonCell (crop t)).1, IsInterior (rootHeadPatch t) j ∧
        originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) j)=v := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (vertexIndexEquiv (packAngleTree t)).surjective v
    apply (retainedOriginal_iff_image t ht i).mp
    have hh := original_head_blob_retained t ht _ h
    simpa only [Equiv.symm_apply_apply] using hh
  · rintro ⟨j,hj,rfl⟩
    exact rootHead_original_blob_inclusion t ht j hj

def originalInteriorMap (t : AngleTree) : InteriorIndex (rootHeadPatch t) → Vertex (.inl (packAngleTree t)) :=
  fun i => originalVertex t (interiorGeometricVertex (rootHeadPatch t) (rootHeadAngles t) i)

theorem originalInteriorMap_injective (t : AngleTree) : Function.Injective (originalInteriorMap t) :=
  (originalVertex_injective t).comp (interiorGeometricVertex (rootHeadPatch t) (rootHeadAngles t)).injective

theorem originalInteriorMap_range (t : AngleTree) (ht : allPositive t) :
    Set.range (originalInteriorMap t)=
      {v | blobProjection (.inl (packAngleTree t)) v=blobProjection (.inl (packAngleTree t)) (headVertex t)} := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact rootHead_original_blob_inclusion t ht (interiorEmbedding (rootHeadPatch t) i) ⟨i,rfl⟩
  · intro hv
    obtain ⟨j,hj,hv⟩ := (rootHead_original_blob_iff_image t ht v).mp hv
    obtain ⟨i,hi⟩ := hj
    exact ⟨i,(congrArg (fun j => originalVertex t (vertexIndexEquiv (skeletonCell (crop t)) j)) hi).trans hv⟩

theorem original_head_blob_vertex_count (t : AngleTree) (ht : allPositive t) :
    associatedVertexCount (.inl (packAngleTree t))
      (blobProjection (.inl (packAngleTree t)) (headVertex t))=associatedCount (rootHeadPatch t) := by
  change Nat.card {v | blobProjection (.inl (packAngleTree t)) v=
    blobProjection (.inl (packAngleTree t)) (headVertex t)}= _
  rw [←originalInteriorMap_range t ht]
  rw [Nat.card_congr (Equiv.ofInjective _ (originalInteriorMap_injective t)).symm]
  rfl

theorem original_head_blob_count_degree (t : AngleTree) (ht : allPositive t) :
    associatedVertexCount (.inl (packAngleTree t))
      (blobProjection (.inl (packAngleTree t)) (headVertex t))=
        VertexRoot.totalDegree (rootHeadPatch t)-2+redBit (rootHeadPatch t) := by
  rw [original_head_blob_vertex_count t ht,associatedCount_degree_formula]

end WP.V5.Brownian.BC.ComponentOriginal
