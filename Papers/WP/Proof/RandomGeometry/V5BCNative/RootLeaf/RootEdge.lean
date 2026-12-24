import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions

noncomputable section
namespace WP.V5.Brownian.BC.RootLeaf
open Common WP.V5.Brownian.BC.Geometry VertexRoot Set

def codeHead (c : Code) : Vertex c := addressVertex c [] (by rfl)

theorem paired_root_ports (c : Code) (v : Vertex c) (j k : Fin 3)
    (h : Paired c (rootVertex c) j v k) : j=0 ∧ v=codeHead c ∧ k=0 := by
  rcases h with h | h
  · rcases h with ⟨hk,p,hv,hr | hc⟩
    · rcases hr with ⟨rfl,_,hj⟩
      exact ⟨hj,Subtype.ext hv,hk⟩
    · obtain ⟨q,b,_,hbad,_⟩ := hc
      cases hbad
  · obtain ⟨_,p,hbad,_⟩ := h
    cases hbad

theorem noncut_symm (c : Code) {u v : Vertex c} (h : NoncutNeighbours c u v) :
    NoncutNeighbours c v u := by
  obtain ⟨j,k,hp,hn⟩ := h
  refine ⟨k,j,?_,?_⟩
  · exact hp.elim Or.inr Or.inl
  · rintro ⟨hv,hu⟩
    exact hn ⟨hu,hv⟩

theorem no_noncut_root (c : Code)
    (hc : CutPair c (rootVertex c) 0 (codeHead c) 0) (v : Vertex c) :
    ¬NoncutNeighbours c (rootVertex c) v := by
  rintro ⟨j,k,hp,hn⟩
  rcases paired_root_ports c v j k hp with ⟨rfl,rfl,rfl⟩
  exact hn hc.2

/-- No local-path substitution: this is the FULL original quotient component
under EqvGen of actual NoncutNeighbours, isolated by its unique cut edge. -/
theorem root_blob_singleton (c : Code)
    (hc : CutPair c (rootVertex c) 0 (codeHead c) 0) (v : Vertex c) :
    blobProjection c v=blobProjection c (rootVertex c) ↔ v=rootVertex c := by
  have hp {u v : Vertex c} (h : NoncutNeighbours c u v) :
      u=rootVertex c ↔ v=rootVertex c := by
    constructor
    · intro hu
      subst u
      exact False.elim (no_noncut_root c hc v h)
    · intro hv
      subst v
      exact False.elim (no_noncut_root c hc u (noncut_symm c h))
  have he {u v : Vertex c} (h : Relation.EqvGen (NoncutNeighbours c) u v) :
      u=rootVertex c ↔ v=rootVertex c := by
    induction h with
    | rel a b hab => exact hp hab
    | refl a => rfl
    | symm a b hab ih => exact ih.symm
    | trans a b d hab hbd ih₁ ih₂ => exact ih₁.trans ih₂
  constructor
  · intro h
    exact (he ((blobProjection_eq_iff c v (rootVertex c)).mp h)).mpr rfl
  · rintro rfl
    rfl

def rootBlobEquiv (c : Code) (hc : CutPair c (rootVertex c) 0 (codeHead c) 0) :
    BlobVertices c (blobProjection c (rootVertex c)) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨rootVertex c,rfl⟩
  left_inv v := Subtype.ext ((root_blob_singleton c hc v.val).mp v.property).symm
  right_inv _ := rfl

theorem root_blob_vertex_count (c : Code) (hc : CutPair c (rootVertex c) 0 (codeHead c) 0) :
    associatedVertexCount c (blobProjection c (rootVertex c))=1 := by
  change Nat.card (BlobVertices c (blobProjection c (rootVertex c)))=1
  exact (Nat.card_congr (rootBlobEquiv c hc)).trans (by simp)


end WP.V5.Brownian.BC.RootLeaf
