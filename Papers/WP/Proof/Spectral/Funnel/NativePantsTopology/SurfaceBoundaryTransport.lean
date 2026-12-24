import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.CorePantsBoundaryChart

/-! Boundary transport uses equality of FULL actual surface records, never
numeric labels or only a complete-quotient homeomorphism. -/
noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

def surfacePointHomeomorph {S T : QuotientSurface.{u}} (h : S=T) : S.Point ≃ₜ T.Point := by
  cases h
  exact Homeomorph.refl _

theorem surfacePointHomeomorph_boundary {S T : QuotientSurface.{u}} (h : S=T) (p : S.Point) :
    p ∈ S.project '' frontier S.domain ↔
      surfacePointHomeomorph h p ∈ T.project '' frontier T.domain := by
  cases h
  rfl

theorem quotient_surface_boundary_iff (Gamma : Subgroup SL(2,ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
    (hI : (interior K).Nonempty) (hgeo : LocallyGeodesicBoundary K)
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤)
    (p : (quotientSurface Gamma K hi hc hconv hI hgeo hf).Point) :
    p ∈ (quotientSurface Gamma K hi hc hconv hI hgeo hf).project '' frontier K ↔
      p ∈ boundary Gamma K := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ((quotientSurface Gamma K hi hc hconv hI hgeo hf).project x).val ∈
      frontier (imageDomain Gamma K)
    rw [quotientSurface_projection_value Gamma K hi hc hconv hI hgeo hf x
      (by simpa only [hc.closure_eq] using (frontier_subset_closure hx))]
    rw [←WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq Gamma K hi]
    exact ⟨x,hx,rfl⟩
  · intro hp
    change p.val ∈ frontier (imageDomain Gamma K) at hp
    rw [←WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq Gamma K hi] at hp
    obtain ⟨x,hx,hxp⟩ := hp
    refine ⟨x,hx,Subtype.ext ?_⟩
    exact (quotientSurface_projection_value Gamma K hi hc hconv hI hgeo hf x
      (by simpa only [hc.closure_eq] using (frontier_subset_closure hx))).trans hxp

end WP.V5.Spectral.NativePantsBoundaryProof
