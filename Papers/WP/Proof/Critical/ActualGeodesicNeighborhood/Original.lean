import Papers.WP.Proof.External.GeodesicRegularNeighborhood
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TransportConsequence

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GeodesicNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- The strong ordinary specification is supplied by precisely ONE reviewed
classical leaf. All actual transports remain the frozen genuine proofs. -/
theorem classical_small_neighborhood_target : GeodesicSmallRegularNeighborhoodTarget :=
  Classical.geodesic_small_regular_neighborhood

theorem actual_source_small_neighborhood (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (N : EmbeddedNetwork.{u,0} B.surface.Point)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t))
    (U : Set B.surface.Point) (hU : IsOpen U) (hNU : N.support ⊆ U) :
    ∃ D : NeighborhoodData N, D.region ⊆ U :=
  actual_source_small_neighborhood_of_ordinary_target B hc l classical_small_neighborhood_target
    N ha U hU hNU

theorem actual_tuple_neighborhood (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) :
    Nonempty (NeighborhoodData (ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength)) :=
  actual_tuple_neighborhood_of_ordinary_target B hc l
    (small_target_to_target classical_small_neighborhood_target) γ hinj hsimple L hL hlength

theorem actual_cluster_neighborhood (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (c : CurveCluster B γ) :
    Nonempty (NeighborhoodData (CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength c)) :=
  actual_cluster_neighborhood_of_ordinary_target B hc l
    (small_target_to_target classical_small_neighborhood_target) γ hinj hsimple L hL hlength c

end WP.V5.Stage1.GeodesicNeighborhood
