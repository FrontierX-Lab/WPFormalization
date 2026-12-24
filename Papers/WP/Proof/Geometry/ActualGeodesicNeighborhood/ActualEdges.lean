import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.Specification
import Papers.WP.Proof.Geometry.CoherentSL.Source
import Papers.WP.Proof.Critical.ActualCarrierGroup

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GeodesicNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration NeighborhoodTransport

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance sourceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance sourceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The original source projection and actual SL quotient are identified
on EVERY parameter, using the SAME given lift and genuine source isometry. -/
theorem actualSL_geodesic_edges (N : EmbeddedNetwork.{u,0} B.surface.Point)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t)) :
    ProjectedGeodesicEdges l.group
      (mapNetwork (CoherentLift.sourceIsometry B.surface hc l).symm N) := by
  intro a
  obtain ⟨axis, hi, he⟩ := ha a
  refine ⟨axis, hi, fun t => ?_⟩
  change (CoherentLift.sourceIsometry B.surface hc l).symm (N.curve a t) = _
  rw [he, ← CoherentLift.sourceIsometry_projection B.surface hc l]
  exact (CoherentLift.sourceIsometry B.surface hc l).symm_apply_apply _

theorem actual_tuple_geodesic_edges {r : ℕ} (γ : Fin r → B.curves.Primitive)
    (hinj : Function.Injective γ) (hsimple : ∀ i, SimpleTrace B (γ i))
    (L : ℝ) (hL : 0 < L) (hlength : ∀ i, B.curves.length (γ i) ≤ L) :
    ProjectedGeodesicEdges l.group
      (mapNetwork (CoherentLift.sourceIsometry B.surface hc l).symm
        (ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength)) := by
  apply actualSL_geodesic_edges
  intro a
  exact ⟨(B.curves.representative (γ a.1)).axis,
    (B.curves.representative (γ a.1)).isometry, fun _ => rfl⟩

theorem actual_cluster_geodesic_edges {r : ℕ} (γ : Fin r → B.curves.Primitive)
    (hinj : Function.Injective γ) (hsimple : ∀ i, SimpleTrace B (γ i))
    (L : ℝ) (hL : 0 < L) (hlength : ∀ i, B.curves.length (γ i) ≤ L)
    (c : CurveCluster B γ) :
    ProjectedGeodesicEdges l.group
      (mapNetwork (CoherentLift.sourceIsometry B.surface hc l).symm
        (CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength c)) := by
  apply actualSL_geodesic_edges
  intro a
  exact ⟨(B.curves.representative ((clusterTuple B γ c) a.1)).axis,
    (B.curves.representative ((clusterTuple B γ c) a.1)).isometry, fun _ => rfl⟩

end WP.V5.Stage1.GeodesicNeighborhood
