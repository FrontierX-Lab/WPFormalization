import Papers.WP.Proof.Geometry.ActualFiniteCutGluingPresentation

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ)
variable {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ)

/-- The REAL part of the original closed affine region. Norm-one ideal points are absent. -/
def realKleinRegion : Set ℂ := affineRegion f ∩ ball (0 : ℂ) 1

variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)

include hpoint in
/-- True pointwise real membership gives the exact OPEN-disk image, not false whole P. -/
lemma klein_image_eq_realKleinRegion :
    klein '' fundamentalDomain Γ C o = realKleinRegion f := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(hpoint x).mp hx, ?_⟩
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  · rintro ⟨hwP, hwB⟩
    let x : ℍ := kleinHomeomorph.symm ⟨w, hwB⟩
    have hx : klein x = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hwB⟩)
    exact ⟨x, (hpoint x).mpr (hx.symm ▸ hwP), hx⟩

/-- The original Klein HOMEOMORPHISM restricted to the true same relative domain. -/
def realKleinDomainHomeomorph : fundamentalDomain Γ C o ≃ₜ realKleinRegion f :=
  (klein_chart_openEmbedding.isEmbedding.homeomorphImage (fundamentalDomain Γ C o)).trans
    (Homeomorph.setCongr (klein_image_eq_realKleinRegion Γ C o f hpoint))

lemma realKleinDomainHomeomorph_coe (x : fundamentalDomain Γ C o) :
    (realKleinDomainHomeomorph Γ C o f hpoint x).val = klein x := rfl

lemma realKleinDomainHomeomorph_symm_coe (w : realKleinRegion f) :
    klein ((realKleinDomainHomeomorph Γ C o f hpoint).symm w) = w.val :=
  congrArg Subtype.val ((realKleinDomainHomeomorph Γ C o f hpoint).apply_symm_apply w)

/-- Original actual orbit projection in the true real Klein coordinates. -/
def realKleinProjection (w : realKleinRegion f) : Space Γ C :=
  fundamentalProjection Γ C o ((realKleinDomainHomeomorph Γ C o f hpoint).symm w)

lemma continuous_realKleinProjection : Continuous (realKleinProjection Γ C o f hpoint) :=
  (continuous_fundamentalProjection Γ C o).comp
    (realKleinDomainHomeomorph Γ C o f hpoint).symm.continuous

variable [DiscreteTopology Γ] (hInv : Invariant Γ C)
include hInv in
/-- Quotientness is inherited from the ALREADY proved hf-free closed/onto original
fundamental projection. Neither compact Q nor whole subgroup finite area is needed. -/
lemma realKleinProjection_quotient : IsQuotientMap (realKleinProjection Γ C o f hpoint) :=
  (fundamentalProjection_quotient Γ C o hInv).comp
    (realKleinDomainHomeomorph Γ C o f hpoint).symm.isQuotientMap

end WP.Geometry.HyperbolicModel.ConvexDomain
