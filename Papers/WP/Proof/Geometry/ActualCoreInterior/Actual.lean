import Papers.WP.Proof.Geometry.ActualCoreInterior.Source

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreInterior
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

include hc l

/-- The literal projected actual path-hull interior is open in the SAME
original surface. No arbitrary support image is supplied as a field. -/
theorem projectedPathHull_interior_open : IsOpen
    (B.surface.project '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z))) :=
  convex_interior_source_image_open B.surface hc l _

/-- The connectedness clause is genuinely derived from the actual Klein
convexity and original projection, even before an intrinsic model exists. -/
theorem projectedPathHull_interior_preconnected : IsPreconnected
    (B.surface.project '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z))) :=
  convex_interior_source_image_preconnected B.surface hc l _ (CarrierHull.hull_convex _)

theorem projectedCore_interior_open : IsOpen
    (B.surface.project '' interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :=
  convex_interior_source_image_open B.surface hc l _

theorem projectedCore_interior_preconnected : IsPreconnected
    (B.surface.project '' interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) :=
  convex_interior_source_image_preconnected B.surface hc l _ (CoreCover.coreDomain_convex _)

end WP.V5.Stage1.CoreInterior
