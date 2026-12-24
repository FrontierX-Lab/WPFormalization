import Papers.WP.Proof.Geometry.ActualCarrierCore.HullInvariant

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierHull
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint

/-- Actual hull/core equality for the literal upstairs path carrier and its
TRUE monodromy image in the SAME original source PSL deck group. This does
not assume an intrinsic supporting piece, area budget, or recording datum. -/
theorem liftedPathHull_eq_core (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (z : ℍ)
    (hz : B.surface.project z ∈ carrier B s) :
    closedGeodesicHull (liftedPathCarrier B s z) =
      CoreCover.coreDomain (carrierPSLGroup B hc l s z hz) := by
  apply Subset.antisymm
  · exact CoreCover.hull_minimal _ _ (CoreCover.coreDomain_closed _)
      (CoreCover.coreDomain_convex _) (liftedPathCarrier_subset_core B hc l s z hz)
  · apply CoreCover.coreDomain_subset_invariant_convex _ _ (hull_closed _) (hull_convex _)
    · exact ⟨z, CoreCover.hull_contains _ (JoinedIn.refl hz)⟩
    · exact liftedPathHull_invariant B hc l s z hz

end WP.V5.Stage1.CarrierHull
