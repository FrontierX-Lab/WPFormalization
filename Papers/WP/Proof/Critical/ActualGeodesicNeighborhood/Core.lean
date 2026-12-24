import Papers.WP.Proof.Critical.ActualGeodesicNeighborhood.Original
import Papers.WP.Proof.Geometry.ActualNeighborhoodCoreMap.GeodesicApplication

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GeodesicNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- The complete actual small-neighborhood/core-map construction now has
no pending ordinary-target, neighborhood, containment or pi1 premise.
Only the normal genuine finite projected-geodesic carrier data remain. -/
theorem exists_neighborhood_core_map (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s : Finset B.curves.Primitive) (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    let Q := CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
    ∃ D : NeighborhoodData N, ∃ f : C(D.region, Q.model.surface.Point),
      D.region ⊆ Q.point '' intrinsicInterior Q.model ∧
      (∀ p, Q.point (f p) = p.val) ∧
      (∀ p, f p ∈ intrinsicInterior Q.model) ∧
      (∀ p, Function.Surjective (FundamentalGroup.map f p)) :=
  NeighborhoodCore.exists_neighborhood_core_map_of_ordinary_target
    classical_small_neighborhood_target B hc l s z hz N hN hNon ha

end WP.V5.Stage1.GeodesicNeighborhood
