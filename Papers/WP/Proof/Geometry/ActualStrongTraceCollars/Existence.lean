import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars
import Papers.WP.Proof.External.GeodesicCollaredRegularNeighborhood
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdges

/-! OWN actual strong-neighborhood existence. One produced D is retained
in BOTH the region-containment conclusion and its literal spine collar;
no arbitrary weak neighborhood is upgraded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.StrongTrace
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration NeighborhoodTransport GeodesicNeighborhood

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance existenceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance existenceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

include hc l

/-- Actual strong RN at the exact original graph, in every actual open
neighborhood. Literal projected-geodesic edges are a normal geometric
premise with existing actual catalogue producers, not a desired conclusion. -/
theorem actual_source_collared_small_neighborhood
    (N : EmbeddedNetwork.{u,0} B.surface.Point)
    (ha : ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
      ∀ t, N.curve a t = B.surface.project (axis t))
    (U : Set B.surface.Point) (hU : IsOpen U) (hNU : N.support ⊆ U) :
    ∃ D : NeighborhoodData N, D.region ⊆ U ∧ SpineCollars D := by
  let E := CoherentLift.sourceIsometry B.surface hc l
  let M := mapNetwork E.symm N
  have hM : M.support ⊆ E ⁻¹' U := by
    rw [mapNetwork_support]
    rintro _ ⟨p, hp, rfl⟩
    change E (E.symm p) ∈ U
    rw [E.apply_symm_apply]
    exact hNU hp
  obtain ⟨D, hD, hC⟩ := SupportRelativeClassical.collared_small_regular_neighborhood
    l.group M (actualSL_geodesic_edges B hc l N ha)
    (E ⁻¹' U) (hU.preimage E.continuous) hM
  have out : ∃ D' : NeighborhoodData (mapNetwork E M),
      D'.region ⊆ U ∧ SpineCollars D' := by
    refine ⟨mapNeighborhood E M D, ?_, map_spineCollars E M D hC⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hD hp
  exact (mapNetwork_inverse E.symm N) ▸ out

end WP.V5.Stage1.StrongTrace
