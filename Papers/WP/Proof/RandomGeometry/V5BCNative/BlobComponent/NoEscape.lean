import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.PatchCutDefinitions
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.CubicInduction
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The physical patch interior is a union of the actual uncut-edge blob
components. This is proved on the original graph, not assumed by a source. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem patch_noncut_preserves_interior (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v w : VertexIndex p.shape)
    (h : NoncutNeighbours (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)
      (vertexIndexEquiv ⟨p.shape,x⟩ w)) : IsInterior p v ↔ IsInterior p w := by
  rcases h with ⟨j,k,hp,hn⟩
  have hc := hcut v w j k hp
  constructor
  · intro hv
    by_contra hw
    exact hn (hc.2.1 ⟨hv,hw⟩).2
  · intro hw
    by_contra hv
    exact hn (hc.2.2 ⟨hv,hw⟩).2

theorem patch_eqvGen_preserves_interior (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v w : Vertex (.inl ⟨p.shape,x⟩))
    (h : Relation.EqvGen (NoncutNeighbours (.inl ⟨p.shape,x⟩)) v w) :
    IsInterior p ((vertexIndexEquiv ⟨p.shape,x⟩).symm v) ↔
      IsInterior p ((vertexIndexEquiv ⟨p.shape,x⟩).symm w) := by
  induction h with
  | rel a b h =>
    obtain ⟨a,rfl⟩ := (vertexIndexEquiv ⟨p.shape,x⟩).surjective a
    obtain ⟨b,rfl⟩ := (vertexIndexEquiv ⟨p.shape,x⟩).surjective b
    simpa only [Equiv.symm_apply_apply] using patch_noncut_preserves_interior p x hcut a b h
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ hab hbc => exact hab.trans hbc

theorem patch_blob_equality_preserves_interior (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v w : VertexIndex p.shape)
    (h : blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v)=
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ w)) :
    IsInterior p v ↔ IsInterior p w := by
  have he := (blobProjection_eq_iff _ _ _).mp h
  simpa only [Equiv.symm_apply_apply] using patch_eqvGen_preserves_interior p x hcut _ _ he

theorem patch_boundary_not_same_blob (p : PatchShape) (x : Coordinates p.shape)
    (hcut : PatchCutRules p x) (v w : VertexIndex p.shape) (hv : IsInterior p v) (hw : ¬IsInterior p w) :
    blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ v) ≠
      blobProjection (.inl ⟨p.shape,x⟩) (vertexIndexEquiv ⟨p.shape,x⟩ w) := by
  intro h
  exact hw ((patch_blob_equality_preserves_interior p x hcut v w h).mp hv)

end WP.V5.Brownian.BC.CyclicReroot
