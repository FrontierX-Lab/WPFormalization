import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdges

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.GeodesicNeighborhood
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration NeighborhoodTransport

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance consequenceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance consequenceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
include hc l

/-- The true transport implication. The pending ordinary target is explicit;
this theorem does NOT claim it has yet been supplied or approved. -/
theorem actual_tuple_neighborhood_of_ordinary_target (T : GeodesicRegularNeighborhoodTarget)
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) :
    Nonempty (NeighborhoodData (ActualEndpoint.actualNetwork B hc γ hinj hsimple L hL hlength)) := by
  obtain ⟨D⟩ := T l.group _ (actual_tuple_geodesic_edges B hc l γ hinj hsimple L hL hlength)
  exact ⟨pullNeighborhood (CoherentLift.sourceIsometry B.surface hc l).symm _ D⟩

theorem actual_cluster_neighborhood_of_ordinary_target (T : GeodesicRegularNeighborhoodTarget)
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) (c : CurveCluster B γ) :
    Nonempty (NeighborhoodData (CarrierAxes.actualClusterNetwork B hc γ hinj hsimple L hL hlength c)) := by
  obtain ⟨D⟩ := T l.group _ (actual_cluster_geodesic_edges B hc l γ hinj hsimple L hL hlength c)
  exact ⟨pullNeighborhood (CoherentLift.sourceIsometry B.surface hc l).symm _ D⟩

/-- The small-neighborhood implication is proved through the SAME source
isometry. The generic ordinary target remains explicit and uninhabited here. -/
theorem actual_source_small_neighborhood_of_ordinary_target
    (T : GeodesicSmallRegularNeighborhoodTarget)
    (N : EmbeddedNetwork.{u,0} B.surface.Point)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t))
    (U : Set B.surface.Point) (hU : IsOpen U) (hNU : N.support ⊆ U) :
    ∃ D : NeighborhoodData N, D.region ⊆ U := by
  let E := CoherentLift.sourceIsometry B.surface hc l
  let M := mapNetwork E.symm N
  have hM : M.support ⊆ E ⁻¹' U := by
    rw [mapNetwork_support]
    rintro _ ⟨p, hp, rfl⟩
    change E (E.symm p) ∈ U
    rw [E.apply_symm_apply]
    exact hNU hp
  obtain ⟨D, hD⟩ := T l.group M (actualSL_geodesic_edges B hc l N ha)
    (E ⁻¹' U) (hU.preimage E.continuous) hM
  have out : ∃ D' : NeighborhoodData (mapNetwork E M), D'.region ⊆ U := by
    refine ⟨mapNeighborhood E M D, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hD hp
  exact (mapNetwork_inverse E.symm N) ▸ out

end WP.V5.Stage1.GeodesicNeighborhood
