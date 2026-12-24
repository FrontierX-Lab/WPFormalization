import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.Specification
import Papers.WP.Proof.External.GeodesicCollaredRegularNeighborhood

/-! One independently reviewed ordinary local ribbon-neighborhood corollary.
Bryant section3 Theorems3.5–3.6; Lazarus--deMesmay section2 pp8–9;
Hatcher Proposition0.16 supplies the relative finite-PL-pair HEP adjustment
needed for the EXACT boundary retraction. See SOURCES.md and source receipt.
No supporting piece, surviving cycle, paper budget or statistic is returned. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.GeodesicNeighborhood.Classical
open Set WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel

/-- Ordinary arbitrarily-small regular neighborhoods of actual finite
projected-geodesic graphs, with the complete exact existing data record. -/
theorem geodesic_small_regular_neighborhood
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (hN : ProjectedGeodesicEdges Γ N)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hNU : N.support ⊆ U) :
    ∃ D : NeighborhoodData N, D.region ⊆ U := by
  exact (WP.V5.Stage1.SupportRelativeCandidate.collared_target_to_small_target
    WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood) Γ N hN U hU hNU

end WP.V5.Stage1.GeodesicNeighborhood.Classical
