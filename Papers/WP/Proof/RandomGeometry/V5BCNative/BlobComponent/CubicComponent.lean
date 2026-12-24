import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.NoEscape
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! All actual cubic vertices of a valid patch lie in the SAME original
uncut-edge blob quotient, by induction on the fixed finite parent graph. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem patch_internal_paired_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v w : VertexIndex p.shape) (j k : Fin 3)
    (hp : Paired (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) j
      (vertexIndexEquiv ⟨p.shape,x⟩ w) k) (hv : IsInterior p v) (hw : IsInterior p w) :
    blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)=
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ w) := by
  apply (blobProjection_eq_iff _ _ _).mpr
  apply Relation.EqvGen.rel
  refine ⟨j,k,hp,?_⟩
  intro hn
  exact (hcut v w j k hp).1 ⟨hv,hw⟩ ⟨hp,hn⟩

theorem patch_cubic_parent_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (i z : CubicIndex p.shape) (j : Fin 3)
    (h : nodeDirected p.shape (embedCubicNode p.shape i) j (embedCubicNode p.shape z) 0) :
    blobProjection (.inl ⟨p.shape,x⟩)
        (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inl i)))=
      blobProjection (.inl ⟨p.shape,x⟩)
        (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inl z))) := by
  apply patch_internal_paired_same_blob p x hcut _ _ j 0 _
    (isInterior_cubic p i) (isInterior_cubic p z)
  apply (actual_Paired_indexed ⟨p.shape,x⟩ _ _ _ _).mpr
  rw [vertexPartition_cubic,vertexPartition_cubic]
  exact Or.inl ((indexedDirected_nodes p.shape _ j _ 0).mpr h)

theorem patch_all_cubics_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (i0 : CubicIndex p.shape)
    (h0 : nodeAddress p.shape (embedCubicNode p.shape i0)=[]) :
    ∀ i : CubicIndex p.shape,
      blobProjection (.inl ⟨p.shape,x⟩)
          (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inl i)))=
        blobProjection (.inl ⟨p.shape,x⟩)
          (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inl i0))) := by
  apply cubicDirected_induction p.shape
  · intro i hi
    have he : embedCubicNode p.shape i=embedCubicNode p.shape i0 :=
      ((nodeAddress_eq_nil_iff p.shape _).mp hi).trans ((nodeAddress_eq_nil_iff p.shape _).mp h0).symm
    have hv : vertexPartitionEquiv p.shape (Sum.inl i)=vertexPartitionEquiv p.shape (Sum.inl i0) := by
      rw [vertexPartition_cubic,vertexPartition_cubic,he]
    exact congrArg (fun v => blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)) hv
  · intro i z j hp hi
    exact (patch_cubic_parent_same_blob p x hcut i z j hp).symm.trans hi

end WP.V5.Brownian.BC.CyclicReroot
