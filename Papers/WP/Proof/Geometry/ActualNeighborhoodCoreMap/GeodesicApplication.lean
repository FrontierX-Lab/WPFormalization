import Papers.WP.Proof.Geometry.ActualNeighborhoodCoreMap.FundamentalGroup
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TransportConsequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NeighborhoodCore
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- Complete OWN same-core consequence of the explicitly pending ordinary
small-neighborhood target. The source target itself supplies no core map,
pi1 surjectivity, supporting boundary-cycle or paper budget conclusion. -/
theorem exists_neighborhood_core_map_of_ordinary_target
    (T : GeodesicNeighborhood.GeodesicSmallRegularNeighborhoodTarget)
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    let Q := CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
    ∃ D : NeighborhoodData N, ∃ f : C(D.region, Q.model.surface.Point),
      D.region ⊆ Q.point '' intrinsicInterior Q.model ∧
      (∀ p, Q.point (f p) = p.val) ∧
      (∀ p, f p ∈ intrinsicInterior Q.model) ∧
      (∀ p, Function.Surjective (FundamentalGroup.map f p)) := by
  let Q := CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
  obtain ⟨D, hD⟩ := GeodesicNeighborhood.actual_source_small_neighborhood_of_ordinary_target
    B hc l T N ha (Q.point '' intrinsicInterior Q.model) Q.image_open
    (CorePI1.actual_network_subset_pointImage B hc l s z hz N hN hNon)
  exact ⟨D, neighborhoodPoint B hc l s z hz N hN hNon D hD, hD,
    neighborhoodPoint_ambient B hc l s z hz N hN hNon D hD,
    neighborhoodPoint_interior B hc l s z hz N hN hNon D hD,
    neighborhoodPoint_pi1_surjective B hc l s z hz N hN hNon D hD⟩

end WP.V5.Stage1.NeighborhoodCore
