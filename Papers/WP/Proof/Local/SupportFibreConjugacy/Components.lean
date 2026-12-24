import Papers.WP.Proof.Local.SupportFibreConjugacy.Graph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordLines
open WP.V5.Local.WordMinimum WP.V5.Local.BasedCarrier WP.External.ShortSupportingPieceGeometry
open WP.V5.Spectral.QuotientConjugacyProof

/-- Homeomorphisms carry the ACTUAL connected component, without an LPC,
path-component, simple-curve or graph-network assumption. -/
theorem homeomorph_image_connectedComponentIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (G : Set X) (x : X) (hx : x ∈ G) :
    e '' connectedComponentIn G x=connectedComponentIn (e '' G) (e x) := by
  apply Subset.antisymm (e.continuous.continuousOn.image_connectedComponentIn_subset hx)
  intro y hy
  have h := e.symm.continuous.continuousOn.image_connectedComponentIn_subset
    (show e x ∈ e '' G from ⟨x,hx,rfl⟩)
  have hz := h (show e.symm y ∈ e.symm '' connectedComponentIn (e '' G) (e x) from ⟨y,hy,rfl⟩)
  have he : e.symm '' (e '' G)=G := by rw [image_image]; simp
  rw [he,e.symm_apply_apply] at hz
  exact ⟨e.symm y,hz,e.apply_symm_apply y⟩

/-- Literal same-core component fullness is invariant under ONE whole-group
PSL conjugacy. This is an own geometric consequence, not a source field. -/
theorem componentCoreFull_conjugacy (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)
    {j : ℕ} (a : Fin j → PSL2) :
    componentCoreFull Delta (TupleAnnular.shortBasedWords (fun i => C*a i*C⁻¹)) ↔
      componentCoreFull Gamma (TupleAnnular.shortBasedWords a) := by
  let e : ℍ ≃ᵢ ℍ := ⟨(Homeomorph.smul C).toEquiv,isometry_smul ℍ C⟩
  let G := wordGraph Gamma (TupleAnnular.shortBasedWords a)
  have hgraph : wordGraph Delta (TupleAnnular.shortBasedWords (fun i => C*a i*C⁻¹))=e '' G :=
    shortWordGraph_conjugacy Gamma Delta C hC a
  have hcore : CoreCover.coreDomain Delta.val.group=e '' CoreCover.coreDomain Gamma.val.group :=
    conjugate_coreDomain Gamma Delta C hC
  have he (x : ℍ) (hx : x ∈ G) :
      closedGeodesicHull (connectedComponentIn (e '' G) (e x))=
        e '' closedGeodesicHull (connectedComponentIn G x) := by
    have hcomp : e '' connectedComponentIn G x=connectedComponentIn (e '' G) (e x) :=
      homeomorph_image_connectedComponentIn e.toHomeomorph G x hx
    exact (congrArg closedGeodesicHull hcomp.symm).trans (ClusterHulls.hull_image e _)
  constructor
  · rintro ⟨y,hy,hfull⟩
    rw [hgraph] at hy hfull
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨x,hx,?_⟩
    rw [he x hx,hcore] at hfull
    exact (Set.image_injective.mpr e.injective) hfull
  · rintro ⟨x,hx,hfull⟩
    refine ⟨e x,hgraph.symm ▸ (show e x ∈ e '' G from ⟨x,hx,rfl⟩),?_⟩
    rw [hgraph,he x hx,hfull,hcore]

end WP.V5.Local.SupportFibreConjugacy
