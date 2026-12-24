import Papers.WP.Proof.Geometry.ActualRegularNeighborhoodTransport.Inverse
import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.GeodesicNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel

/-- A normal geometric premise: every literal edge curve is the actual
quotient projection of a complete unit-speed hyperbolic geodesic. -/
def ProjectedGeodesicEdges (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) : Prop :=
  ∀ a : N.Edge, ∃ axis : ℝ → ℍ, Isometry axis ∧
    ∀ t, N.curve a t = OrbitSurface.projection Γ (axis t)

/-- Proposed ordinary finite geodesic-graph ribbon-neighborhood corollary.
This definition is NOT an inhabitant or admission. No finite area, finite
generation, supporting core, boundary budget, recording or statistic occurs. -/
def GeodesicRegularNeighborhoodTarget : Prop :=
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)),
    ProjectedGeodesicEdges Γ N → Nonempty (NeighborhoodData N)

/-- The standard arbitrarily-small local version. U is an ordinary open
ambient neighborhood of the actual graph; no supporting piece occurs. -/
def GeodesicSmallRegularNeighborhoodTarget : Prop :=
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)),
    ProjectedGeodesicEdges Γ N → ∀ U : Set (OrbitSurface Γ),
      IsOpen U → N.support ⊆ U → ∃ D : NeighborhoodData N, D.region ⊆ U

/-- The weak specification is a genuine projection, not another source input. -/
theorem small_target_to_target (T : GeodesicSmallRegularNeighborhoodTarget) :
    GeodesicRegularNeighborhoodTarget := by
  intro Γ _ _ N hN
  obtain ⟨D, _⟩ := T Γ N hN Set.univ isOpen_univ (Set.subset_univ _)
  exact ⟨D⟩

end WP.V5.Stage1.GeodesicNeighborhood
