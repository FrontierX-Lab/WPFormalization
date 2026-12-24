import Papers.WP.Proof.RandomGeometry.V5BCNative.BlobComponent.LeafParent
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The SAME physical patch interior is exactly one original blob quotient
class. In particular black stubs are outside the class, and its vertex count
is the actual associatedCount; no source-field component equality. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem patch_nil_interior_equal (p : PatchShape) (hs : p.shape=.nil)
    (v w : VertexIndex p.shape) (hv : IsInterior p v) (hw : IsInterior p w) : v=w := by
  have hsub : Subsingleton (InteriorIndex p) := by
    rcases p with ⟨s,r⟩
    dsimp at hs
    subst s
    cases r with
    | none => change Subsingleton (Empty ⊕ Empty); infer_instance
    | some r => change Subsingleton (Empty ⊕ Unit); infer_instance
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hw
  exact hi.symm.trans ((congrArg (interiorEmbedding p) (hsub.elim i j)).trans hj)

theorem patch_interior_same_head_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (hs : p.shape≠.nil) (i0 : CubicIndex p.shape)
    (h0 : nodeAddress p.shape (embedCubicNode p.shape i0)=[]) :
    ∀ v : VertexIndex p.shape, IsInterior p v →
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)=
        blobProjection (.inl ⟨p.shape,x⟩)
          (vertexIndexEquiv ⟨p.shape,x⟩ (vertexPartitionEquiv p.shape (Sum.inl i0))) := by
  intro v hv
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv p.shape).surjective v
  cases z with
  | inl i => exact patch_all_cubics_same_blob p x hcut i0 h0 i
  | inr q =>
    obtain ⟨i,j,hij⟩ := actual_leaf_cubic_neighbor p.shape hs q
    have hp := (actual_Paired_indexed ⟨p.shape,x⟩ _ j _ 0).mpr hij
    have he := patch_internal_paired_same_blob p x hcut _ _ j 0 hp (isInterior_cubic p i) hv
    exact he.symm.trans (patch_all_cubics_same_blob p x hcut i0 h0 i)

theorem patch_all_interior_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v0 : VertexIndex p.shape) (h0 : IsInterior p v0) :
    ∀ v : VertexIndex p.shape, IsInterior p v →
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)=
        blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v0) := by
  intro v hv
  by_cases hs : p.shape=.nil
  · exact congrArg (fun w => blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ w))
      (patch_nil_interior_equal p hs v v0 hv h0)
  · obtain ⟨i0,hi0⟩ := root_cubic_exists p.shape hs
    exact (patch_interior_same_head_blob p x hcut hs i0 hi0 v hv).trans
      (patch_interior_same_head_blob p x hcut hs i0 hi0 v0 h0).symm

theorem patch_interior_iff_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v0 : VertexIndex p.shape) (h0 : IsInterior p v0) (v : VertexIndex p.shape) :
    IsInterior p v ↔ blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)=
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v0) := by
  constructor
  · exact patch_all_interior_same_blob p x hcut v0 h0 v
  · intro h
    exact (patch_blob_equality_preserves_interior p x hcut v v0 h).mpr h0

end WP.V5.Brownian.BC.CyclicReroot
