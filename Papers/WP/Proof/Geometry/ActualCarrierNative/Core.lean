import Papers.WP.Proof.Geometry.ActualCarrierNative.AmbientMap
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierNative
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

/-- The SAME core is invariant under the inherited literal matrix group. -/
theorem core_invariant : ConvexDomain.Invariant (inheritedLift B hc l s z hz).group
    (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
  intro a x hx
  rw [← CarrierHull.liftedPathHull_eq_core B hc l s z hz] at hx ⊢
  have hp := CarrierHull.liftedPathHull_invariant B hc l s z hz
    ((inheritedLift B hc l s z hz).equivalence a) x hx
  rw [CoherentLift.lift_action] at hp
  exact hp

theorem core_closed : IsClosed (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) :=
  CoreCover.coreDomain_closed _

theorem core_convex : ConvexDomain.GeodesicallyConvex
    (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) :=
  CoreCover.coreDomain_convex _

/-- Literal core image under the real map between the complete inherited
quotient and the original source. No bordered completion is postulated. -/
theorem ambient_core_image : ambientMap B hc l s z hz ''
    (OrbitSurface.projection (inheritedLift B hc l s z hz).group ''
      CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) =
      B.surface.project '' closedGeodesicHull (CarrierHull.liftedPathCarrier B s z) := by
  rw [ambientMap_projection_image, CarrierHull.liftedPathHull_eq_core]

theorem ambient_core_interior_image : ambientMap B hc l s z hz ''
    (OrbitSurface.projection (inheritedLift B hc l s z hz).group ''
      interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) =
      B.surface.project '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)) := by
  rw [ambientMap_projection_image, CarrierHull.liftedPathHull_eq_core]

end WP.V5.Stage1.CarrierNative
