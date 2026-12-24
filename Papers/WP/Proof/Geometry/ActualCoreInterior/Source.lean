import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreInterior
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (l : SL2Lift (sourceDeck S))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l

include hc l

theorem source_projection_continuous : Continuous S.project := by
  change Continuous (CoherentLift.sourceIsometry S hc l ∘ OrbitSurface.projection l.group)
  exact (CoherentLift.sourceIsometry S hc l).continuous.comp (OrbitSurface.continuous_projection l.group)

theorem source_projection_open : IsOpenMap S.project := by
  change IsOpenMap (CoherentLift.sourceIsometry S hc l ∘ OrbitSurface.projection l.group)
  exact (CoherentLift.sourceIsometry S hc l).toHomeomorph.isOpenMap.comp
    (OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap

theorem convex_interior_source_image_open (C : Set ℍ) :
    IsOpen (S.project '' interior C) := source_projection_open S hc l _ isOpen_interior

theorem convex_interior_source_image_preconnected (C : Set ℍ) (hC : ConvexDomain.GeodesicallyConvex C) :
    IsPreconnected (S.project '' interior C) :=
  (geodesic_convex_interior_preconnected C hC).image S.project
    (source_projection_continuous S hc l).continuousOn

end WP.V5.Stage1.CoreInterior
