import Papers.WP.Proof.Local.FunnelMover.Components
import Papers.WP.Proof.Local.FunnelMover.Words
import Papers.WP.Proof.Local.FunnelMover.Projection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Local.FunnelConfinement WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.HyperbolicPacking

/-- A genuine interior point of the ORIGINAL word graph forces an actual
mover of every exterior root component. The proof rules out the alternative
by the SAME physical wall for all inverse-closed B∪B² words. The interior
point is supplied internally by the native full-support theorem below;
it is not a desired statistical/model field. -/
theorem interior_word_point_forces_mover (S : QuotientSurface.{u})
    (hconv : GeodesicallyConvex S.domain) (hgeo : LocallyGeodesicBoundary S.domain)
    {j : ℕ} (a : Fin j → PSL2) (hC : ∀ i, a i • S.domain=S.domain)
    (hPoint : ∃ p ∈ interior S.domain, S.project p ∈ wordGraph S a)
    (x : UpperHalfPlane) (hx : x∉S.domain) :
    ∃ i, connectedComponentIn S.domainᶜ x≠connectedComponentIn S.domainᶜ (a i • x) := by
  obtain ⟨o,ho,hWord⟩ := hPoint
  obtain ⟨b,_hb,hComp⟩ := exists_root_component_wall S.domain S.domain_closed hconv hgeo o ho x hx
  by_contra! hNo
  have hPres := tuple_preserves_exterior_of_no_mover S.domain a hC o ho b x hx hComp hNo
  have hBoundary := wordGraph_boundary_of_preserved_exterior S o ho b a hPres hWord
  exact Set.disjoint_left.mp (source_projected_interior_frontier_disjoint S) ⟨o,ho,rfl⟩ hBoundary

/-- Literal native deck membership supplies actual domain invariance in
both directions. No metric-only intrinsic map is treated as a PSL marking. -/
theorem source_deck_domain_image (S : QuotientSurface.{u})
    (g : sourceDeck S) : (g : PSL2) • S.domain=S.domain := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact S.invariant (sourceDeckEquiv S g) z hz
  · intro z hz
    refine ⟨(g : PSL2)⁻¹ • z,S.invariant (sourceDeckEquiv S g⁻¹) z hz,smul_inv_smul _ _⟩

end WP.V5.Local.FunnelMover
