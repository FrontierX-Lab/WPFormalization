import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCollaredNeighborhood

/-! The original finite geodesic graph admits the small ordinary
regular neighborhood with actual boundary-to-spine collars. -/

noncomputable section

namespace WP.V5.Stage1.SupportRelativeClassical

open WP.V5.Stage1.SupportRelativeCandidate WP.V5.Stage1.GeodesicNeighborhood

/-- Small geodesic regular neighborhoods with actual collars to their
original spine on the same produced neighborhood data. -/
theorem collared_small_regular_neighborhood :
    GeodesicCollaredSmallRegularNeighborhoodTarget :=
  actual_geodesic_collared_small_regular_neighborhood

end WP.V5.Stage1.SupportRelativeClassical
