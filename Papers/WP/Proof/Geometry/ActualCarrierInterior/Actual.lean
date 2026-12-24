import Papers.WP.Proof.Geometry.ActualCarrierInterior.Nonannular
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierInterior
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)

include N hN hNon

/-- The actual original nonannular carrier lies wholly in the INTERIOR of
the same TRUE monodromy core. Only the isolated ordinary finite-type core
geometry theorem supplies core regularity/nondegeneracy; wall avoidance
and the noncyclic contradiction are own proved geometry. -/
theorem actual_carrier_subset_core_interior : CarrierHull.liftedPathCarrier B s z ⊆
    interior (WP.V5.Local.CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
  let : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) := FGCore.actualPSL_discrete B hc l s z hz
  let : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ := FGCore.actualPSL_free B hc l s z hz
  have hgeo := FGCore.Classical.finitelyGenerated_core_geometry (CarrierHull.carrierPSLGroup B hc l s z hz)
    (CarrierNative.inheritedLift B hc l s z hz)
    (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
    (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)
  obtain ⟨o, ho⟩ := hgeo.1
  exact original_carrier_subset_interior B hc l s z hz N hN hNon _ (CoreCover.coreDomain_closed _)
    (CoreCover.coreDomain_convex _) hgeo.2.1 o ho (CarrierHull.liftedPathCarrier_subset_core B hc l s z hz)

/-- EVERY point of EVERY original carried trace lies in the actual
projected core interior. The required upstairs point comes from the proved
actual carrier quotient bijection, not an assumed containing piece. -/
theorem original_traces_subset_projected_core_interior (γ : B.curves.Primitive) (hγ : γ ∈ s) :
    B.curves.trace γ ⊆ B.surface.project ''
      interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
  intro p hp
  let pK : carrier B s := ⟨p, mem_iUnion₂.mpr ⟨γ, hγ, hp⟩⟩
  obtain ⟨q, hq⟩ := CarrierNative.quotientCarrierMap_surjective B hc l s z hz N hN pK
  obtain ⟨w, hw, he⟩ := q.property
  refine ⟨w, actual_carrier_subset_core_interior B hc l s z hz N hN hNon hw, ?_⟩
  have hp' := congrArg Subtype.val hq
  change CarrierNative.ambientMap B hc l s z hz q.val = p at hp'
  rw [← he, CarrierNative.ambientMap_projection] at hp'
  exact hp'

end WP.V5.Stage1.CarrierInterior
