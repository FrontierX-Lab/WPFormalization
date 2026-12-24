import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.CollarCharts
import Papers.WP.Proof.Geometry.ActualCoreHalfPlaneAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! A genuine atlas on the SAME neighborhood subtype topology: ambient
interior charts and the actual collar charts. Its intrinsic boundary is
proved equal to the original physical frontier, not assumed as compatibility. -/

noncomputable section
open Set Topology
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.OneBoundaryAtlas

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1 WP.Geometry.HyperbolicCusps

variable {X : Type} [MetricSpace X] [ChartedSpace ℂ X]

/-- The actual ambient interior included into its unchanged closed subtype. -/
def regionInteriorInclusion (K : Set X) : interior K → K :=
  fun p => ⟨p.val, interior_subset p.property⟩

omit [ChartedSpace ℂ X] in
theorem regionInteriorInclusion_isOpenEmbedding (K : Set X) :
    IsOpenEmbedding (regionInteriorInclusion K) := by
  have he : IsEmbedding (regionInteriorInclusion K) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : range (regionInteriorInclusion K) = Subtype.val ⁻¹' interior K := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.property
    · intro hp
      exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
  rw [hr]
  exact isOpen_interior.preimage continuous_subtype_val

def regionInteriorHalfChart (K : Set X) (p : K) (hp : p.val ∈ interior K) :
    OpenPartialHomeomorph K (EuclideanHalfSpace 2) := by
  let U : TopologicalSpace.Opens X := ⟨interior K, isOpen_interior⟩
  let hU : Nonempty U := ⟨⟨p.val, hp⟩⟩
  let e : OpenPartialHomeomorph U (EuclideanHalfSpace 2) :=
    ((chartAt ℂ p.val).subtypeRestr hU).trans
      (complexHalfPlaneInterior_isOpenEmbedding.toOpenPartialHomeomorph complexHalfPlaneInterior)
  exact e.lift_openEmbedding (regionInteriorInclusion_isOpenEmbedding K)

theorem regionInteriorHalfChart_mem_source (K : Set X) (p : K) (hp : p.val ∈ interior K) :
    p ∈ (regionInteriorHalfChart K p hp).source := by
  refine ⟨⟨p.val, hp⟩, ?_, Subtype.ext rfl⟩
  exact ⟨⟨mem_univ _, mem_chart_source ℂ p.val⟩, mem_univ _⟩

theorem regionInteriorHalfChart_source_interior (K : Set X) (p : K)
    (hp : p.val ∈ interior K) (q : K) (hq : q ∈ (regionInteriorHalfChart K p hp).source) :
    q.val ∈ interior K := by
  obtain ⟨q, _, rfl⟩ := hq
  exact q.property

theorem regionInteriorHalfChart_normal_pos (K : Set X) (p : K)
    (hp : p.val ∈ interior K) (q : K) (hq : q ∈ (regionInteriorHalfChart K p hp).source) :
    0 < (regionInteriorHalfChart K p hp q).val 0 := by
  obtain ⟨q, _, rfl⟩ := hq
  rw [regionInteriorHalfChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  exact Real.exp_pos _

variable (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)
    (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1) (hC : StrongTrace.SpineCollars D)

/-- Only the real ambient-interior and SAME-D collar charts are in this atlas. -/
def regionHalfAtlas : Set (OpenPartialHomeomorph D.region (EuclideanHalfSpace 2)) :=
  {e | (∃ (p : D.region) (hp : p.val ∈ interior D.region),
      e = regionInteriorHalfChart D.region p hp) ∨
    ∃ a : ℝ, e = actualCollarHalfChart N D hcard hC a}

theorem regionHalfChart_exists (p : D.region) :
    ∃ e ∈ regionHalfAtlas N D hcard hC, p ∈ e.source := by
  classical
  by_cases hp : p.val ∈ interior D.region
  · exact ⟨_, Or.inl ⟨p, hp, rfl⟩, regionInteriorHalfChart_mem_source D.region p hp⟩
  · have hG : p.val ∉ N.support := fun h => hp (D.support_interior h)
    obtain ⟨a, ha⟩ := actualCollarHalfChart_cover N D hcard hC p hG
    exact ⟨_, Or.inr ⟨a, rfl⟩, ha⟩

@[instance_reducible]
def actualRegionChartedSpace : ChartedSpace (EuclideanHalfSpace 2) D.region where
  atlas := regionHalfAtlas N D hcard hC
  chartAt p := (regionHalfChart_exists N D hcard hC p).choose
  mem_chart_source p := (regionHalfChart_exists N D hcard hC p).choose_spec.2
  chart_mem_atlas p := (regionHalfChart_exists N D hcard hC p).choose_spec.1

theorem actualRegionIsManifoldZero :
    letI := actualRegionChartedSpace N D hcard hC
    IsManifold (𝓡∂ 2) 0 D.region := by
  let := actualRegionChartedSpace N D hcard hC
  infer_instance

/-- Every actual chart, not just an asserted preferred label, has precisely
zero normal coordinate on the original physical frontier. -/
theorem regionHalfAtlas_zero_iff (e : OpenPartialHomeomorph D.region (EuclideanHalfSpace 2))
    (he : e ∈ regionHalfAtlas N D hcard hC) (p : D.region) (hp : p ∈ e.source) :
    (e p).val 0 = 0 ↔ p.val ∈ frontier D.region := by
  rcases he with ⟨q, hq, rfl⟩ | ⟨a, rfl⟩
  · have hi := regionInteriorHalfChart_source_interior D.region q hq p hp
    have hn := regionInteriorHalfChart_normal_pos D.region q hq p hp
    exact iff_of_false (ne_of_gt hn) (fun hf => hf.2 hi)
  · exact actualCollarHalfChart_frontier_iff N D hcard hC a p hp

theorem actualRegion_boundary :
    letI := actualRegionChartedSpace N D hcard hC
    ModelWithCorners.boundary (I := 𝓡∂ 2) D.region = Subtype.val ⁻¹' frontier D.region := by
  let := actualRegionChartedSpace N D hcard hC
  ext p
  have h := regionHalfAtlas_zero_iff N D hcard hC (chartAt (EuclideanHalfSpace 2) p)
    (chart_mem_atlas (EuclideanHalfSpace 2) p) p (mem_chart_source (EuclideanHalfSpace 2) p)
  simpa only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    extChartAt_coe, Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_preimage, mem_ofPred_eq, eq_comm] using h

end WP.V5.Local.ConformalWitness.OneBoundaryAtlas

namespace WP.V5.Local.ConformalWitness.OneBoundaryAtlas

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.CompactTopology

/-- Actual native quotient charts; no finite-area/C3/manifold existence field. -/
@[instance_reducible]
def actualAmbientChartedSpace (Gamma : SurfaceGroup) : ChartedSpace ℂ (OrbitSurface Gamma) :=
  (projection_isLocalHomeomorph Gamma).chartedSpace (projection_surjective Gamma)

/-- The SAME actual original neighborhood receives its internally constructed
native atlas, exact manifold boundary/frontier, and whole actual circle. -/
theorem exists_actual_region_atlas (Gamma : SurfaceGroup) :
    letI := WP.V5.Local.ConformalWitness.ShortNetwork.nativeMetric Gamma
    ∀ (N : WP.Critical.ShortConfiguration.EmbeddedNetwork.{0,0} (OrbitSurface Gamma))
      (D : WP.External.ShortRegularNeighborhoodGeometry.NeighborhoodData N)
      (_hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
      (_hC : WP.V5.Stage1.StrongTrace.SpineCollars D),
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) D.region,
        letI := C
        IsManifold (𝓡∂ 2) 0 D.region ∧
        ModelWithCorners.boundary (I := 𝓡∂ 2) D.region = Subtype.val ⁻¹' frontier D.region ∧
        Nonempty (AddCircle (1 : ℝ) ≃ₜ ModelWithCorners.boundary (I := 𝓡∂ 2) D.region) := by
  let := WP.V5.Local.ConformalWitness.ShortNetwork.nativeMetric Gamma
  intro N D hcard hC
  let := actualAmbientChartedSpace Gamma
  let C := actualRegionChartedSpace N D hcard hC
  have hM := actualRegionIsManifoldZero N D hcard hC
  have hB := actualRegion_boundary N D hcard hC
  exact ⟨C, hM, hB, ⟨(boundaryCircleHomeomorph N D hcard).trans
    (Homeomorph.setCongr hB.symm)⟩⟩

/-- Connectedness is proved on the actual original graph and D's OWN
relative deformation, without a desired connected-neighborhood field. -/
theorem actualRegion_pathConnected (Gamma : SurfaceGroup) (a : Fin 2 → PSL2) :
    letI := WP.V5.Local.ConformalWitness.ShortNetwork.nativeMetric Gamma
    ∀ (N : WP.Critical.ShortConfiguration.EmbeddedNetwork.{0,0} (OrbitSurface Gamma))
      (_hN : N.support = ⋃ i : Fin 2,
        Set.range (WP.V5.Local.ConformalWitness.BasedLoops.projectedSegment Gamma (a i)))
      (D : WP.External.ShortRegularNeighborhoodGeometry.NeighborhoodData N),
      PathConnectedSpace D.region := by
  let := WP.V5.Local.ConformalWitness.ShortNetwork.nativeMetric Gamma
  intro N hN D
  let := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  open WP.V5.Local.ConformalWitness.BasedLoops in
    have hG : IsPathConnected N.support := by
      have hUnion : (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) =
          range (projectedSegment Gamma (a 0)) ∪ range (projectedSegment Gamma (a 1)) := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        · rintro (h | h)
          · exact mem_iUnion.mpr ⟨0, h⟩
          · exact mem_iUnion.mpr ⟨1, h⟩
      rw [hN, hUnion]
      apply (isPathConnected_range (continuous_projectedSegment Gamma (a 0))).union
        (isPathConnected_range (continuous_projectedSegment Gamma (a 1)))
      exact ⟨root Gamma, ⟨0, by simp only [projectedSegment, segment_zero, root]⟩,
        ⟨0, by simp only [projectedSegment, segment_zero, root]⟩⟩
  let := isPathConnected_iff_pathConnectedSpace.mp hG
  exact WP.V5.Stage1.RNRegion.region_pathConnected_of_graph N D

end WP.V5.Local.ConformalWitness.OneBoundaryAtlas
