import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.Specification

/-! UNINHABITED ordinary source-review candidate. A regular PL neighborhood
minus its embedded graph has genuine boundary collars. This is not a
supporting piece, a filled-curve statement, or a length/counting estimate. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SupportRelativeCandidate
open Set WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Geometry.HyperbolicModel
open WP.V5.Stage1.GeodesicNeighborhood

/-- Literal collars between the physical neighborhood frontier and its
embedded spine. Zero is the physical frontier; the infinite direction
approaches the removed graph. No compatibility with the HEP-adjusted
retraction is required or asserted. -/
def NeighborhoodSpineCollars {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)} (D : NeighborhoodData N) : Prop :=
  ∃ E : (BoundaryWalkSpace N D.rotation × Ici (0 : ℝ)) ≃ₜ
      {p : D.region | p.val ∉ N.support},
    ∀ q, (E (q, ⟨0, by simp⟩)).val = (D.boundaryHomeo q).val

/-- Candidate strengthening of the SAME ordinary small-neighborhood source.
No inhabitant is asserted. Actual quotient, literal geodesic edges and every
open neighborhood are retained, including the empty graph case. -/
def GeodesicCollaredSmallRegularNeighborhoodTarget : Prop :=
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)),
    ProjectedGeodesicEdges Γ N → ∀ U : Set (OrbitSurface Γ),
      IsOpen U → N.support ⊆ U →
      ∃ D : NeighborhoodData N, D.region ⊆ U ∧ NeighborhoodSpineCollars D

/-- Exact old small-neighborhood target is a genuine projection of the
proposed stronger target, not a second admitted root. -/
theorem collared_target_to_small_target
    (T : GeodesicCollaredSmallRegularNeighborhoodTarget) :
    GeodesicSmallRegularNeighborhoodTarget := by
  intro Γ _ _ N hN U hU hNU
  obtain ⟨D, hDU, _⟩ := T Γ N hN U hU hNU
  exact ⟨D, hDU⟩

end WP.V5.Stage1.SupportRelativeCandidate
