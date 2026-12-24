import Papers.WP.Proof.Local.ConformalWitness.EmbeddedHalfBoundary.HalfCoordinates
import Papers.WP.Proof.External.ConformalStandardHalfAtlas
import Papers.WP.Proof.Topology.StandardOrientableGenus

noncomputable section
open Set Topology
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

universe u v
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]

/-- Preferred-chart boundary equals the PHYSICAL ambient frontier, for ANY
genuine half-atlas on the SAME subspace K. The C0 atlas is not presumed
compatible with the ambient embedding; both implications were proved by IoD. -/
theorem intrinsic_boundary_eq_frontier (K : Set X)
    [ChartedSpace (EuclideanHalfSpace 2) K] :
    ModelWithCorners.boundary (I := 𝓡∂ 2) K = Subtype.val ⁻¹' frontier K := by
  ext p
  let e := chartAt (EuclideanHalfSpace 2) p
  have hp : p ∈ e.source := mem_chart_source _ p
  have hpos : 0 < (e p).val 0 ↔ p.val ∈ interior K :=
    ⟨interior_of_halfChart_normal_pos K e p hp,
      halfChart_normal_pos_of_interior K e p hp⟩
  have hz : (e p).val 0 = 0 ↔ p.val ∈ frontier K := by
    change (e p).val 0 = 0 ↔ p.val ∈ closure K ∧ p.val ∉ interior K
    rw [and_iff_right (subset_closure p.property), ← hpos]
    exact ⟨fun h => not_lt.mpr h.le, fun h => le_antisymm (not_lt.mp h) (e p).property⟩
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using hz

omit [ChartedSpace (ℝ × ℝ) X] in
/-- Explicit preferred-chart pullback through the GIVEN actual point map.
This chooses no alternate model and changes no underlying topology. -/
@[instance_reducible]
def pullbackHalfAtlas {Y : Type v} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] (E : X ≃ₜ Y) :
    ChartedSpace (EuclideanHalfSpace 2) X where
  atlas := {e | ∃ d ∈ atlas (EuclideanHalfSpace 2) Y,
    e = E.toOpenPartialHomeomorph.trans d}
  chartAt x := E.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 2) (E x))
  mem_chart_source x := ⟨mem_univ x, mem_chart_source _ (E x)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ (E x), rfl⟩

omit [ChartedSpace (ℝ × ℝ) X] in
/-- Entire intrinsic boundary graph for that literal transported atlas. -/
theorem pullbackHalfAtlas_boundary {Y : Type v} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] (E : X ≃ₜ Y) :
    letI := pullbackHalfAtlas E
    ModelWithCorners.boundary (I := 𝓡∂ 2) X =
      E ⁻¹' ModelWithCorners.boundary (I := 𝓡∂ 2) Y := by
  let := pullbackHalfAtlas E
  ext x
  change (extChartAt (𝓡∂ 2) x x ∈ frontier (range (𝓡∂ 2))) ↔
    (extChartAt (𝓡∂ 2) (E x) (E x) ∈ frontier (range (𝓡∂ 2)))
  rfl

end WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary



namespace WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]

/-- ANY original compact-subspace pair boundary is the actual ambient
frontier. The only new ordinary input is the approved STOCK half-atlas;
all embedded K/E transport and physical identification are OWN. -/
theorem pairModel_boundary_eq_physical_frontier (K : Set X) (B : Set K)
    (p b : ℕ) (E : WP.Topology.StandardOrientable.PairModel K B p b) :
    B = Subtype.val ⁻¹' frontier K := by
  obtain ⟨C, _hManifold, hBoundary⟩ := OrdinaryStandardHalfAtlas.stock_half_atlas p b
  let := C
  let CK := pullbackHalfAtlas E.homeomorph
  let := CK
  have htransport := pullbackHalfAtlas_boundary E.homeomorph
  have hphysical := intrinsic_boundary_eq_frontier K
  calc
    B = E.homeomorph ⁻¹' WP.Topology.StandardOrientable.boundary p b := by
      ext x
      exact E.mem_boundary_iff x
    _ = ModelWithCorners.boundary (I := 𝓡∂ 2) K := by
      rw [← hBoundary]
      exact htransport.symm
    _ = Subtype.val ⁻¹' frontier K := hphysical

end WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

namespace WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

/-- The native complex-chart convention of the actual quotient surface.
Only the ambient atlas is re-expressed in real coordinates, never its topology. -/
theorem pairModel_boundary_eq_physical_frontier_complex {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] (K : Set X) (B : Set K)
    (p b : ℕ) (E : WP.Topology.StandardOrientable.PairModel K B p b) :
    B = Subtype.val ⁻¹' frontier K := by
  let : ChartedSpace (ℝ × ℝ) ℂ := Complex.equivRealProdCLM.toHomeomorph.symm.chartedSpace
  let := ChartedSpace.comp (ℝ × ℝ) ℂ X
  exact pairModel_boundary_eq_physical_frontier K B p b E

end WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary
