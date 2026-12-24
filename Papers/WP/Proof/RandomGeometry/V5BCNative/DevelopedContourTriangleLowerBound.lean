import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedContourCDFLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Kernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowVertices

/-! Each complete actual ideal triangle contained in a contour interval
contributes its full original normalized area, as used in (Y.13). -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal unitInterval UpperHalfPlane

namespace WP.V5.Brownian.BC
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open Common FiniteWPAreaLaw

/-- In the actual contour law, each fully visited actual triangle contributes
one over the number of vertices. The inclusion criterion ignores the null
side boundaries, so it can be proved using the interior of each triangle. -/
theorem normalized_contour_law_apply_ge_completed_triangles
    (t : FiniteTree) (R : FiniteRealization t)
    (completed : Finset (Vertex (.inl t))) (s u : I) :
    let G := actualGroup R.geometry.atlas R.geometry.holonomy
    ∀ (readout : OrbitSurface G → I), Measurable readout →
    (∀ v ∈ completed, ∀ᵐ z ∂triangleProbability,
      readout (projection G (R.geometry.atlas.chart v • z.val)) ∈ Icc s u) →
    ((2 * t.1.numLeaves : ℕ) : ℝ≥0∞)⁻¹ * (completed.card : ℝ≥0∞) ≤
      ((WP.V5.Local.Representation.areaRootLaw G).map readout) (Icc s u) := by
  classical
  let Rg := R.geometry
  let : Finite (Vertex (.inl t)) := R.verticesFinite
  let : Fintype (Vertex (.inl t)) := Fintype.ofFinite _
  intro G ψ hψ hIncluded
  rw [← finite_orbit_areaRoot_triangle_sampling t R,Measure.map_apply hψ measurableSet_Icc]
  let E := ψ ⁻¹' Icc s u
  have hE : MeasurableSet E := hψ measurableSet_Icc
  rw [Measure.map_apply Rg.area_preserving.measurable hE]
  have hPre := Rg.area_preserving.measurable hE
  rw [triangleSamplingLaw,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hPre,
    R.vertices_card]
  apply mul_le_mul_of_nonneg_left _ bot_le
  calc
    (completed.card : ℝ≥0∞) = ∑ v ∈ completed, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ v ∈ completed, (triangleProbability.map
        (pieceMap (.inl t) Rg.regular.metric v)) (Rg.isometry ⁻¹' E) := by
      apply Finset.sum_le_sum
      intro v hv
      rw [Measure.map_apply (Rg.regular.pieces_continuous v).measurable hPre]
      let : IsProbabilityMeasure triangleProbability := triangleProbability_probability
      have hFull : ∀ᵐ z ∂triangleProbability,
          z ∈ pieceMap (.inl t) Rg.regular.metric v ⁻¹' (Rg.isometry ⁻¹' E) := by
        filter_upwards [hIncluded v hv] with z hz
        change ψ (Rg.isometry (pieceMap (.inl t) Rg.regular.metric v z)) ∈ Icc s u
        rwa [Rg.onPieces]
      have heq : pieceMap (.inl t) Rg.regular.metric v ⁻¹' (Rg.isometry ⁻¹' E) =ᵐ[triangleProbability]
          (univ : Set Triangle) := by
        filter_upwards [hFull] with z hz
        exact eq_true hz
      rw [measure_congr heq,measure_univ]
    _ ≤ _ := ENNReal.sum_le_tsum completed

/-- Apply the full-triangle bound to the actual raw time marginal used
by the original strict finite WP contour construction. -/
theorem strict_fullAreaContourTimeKernel_apply_ge_completed_triangles {Ω : Type*}
    [MeasurableSpace Ω] (F : ClassicalFiniteGeometrySource)
    (tree : Ω → StrictFiniteTree 0) (hGroup : Measurable (fun w => finiteCofiniteGroup F (tree w)))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω)
    (completed : Finset (Vertex (.inl (tree ω).val))) (s u : I) :
    let Γ := fun w => finiteCofiniteGroup F (tree w)
    let hΓ : Measurable Γ := hGroup
    let R := F.realize (tree ω)
    ∀ (readout : OrbitSurface (Γ ω).val → I), Measurable readout →
    (∀ᵐ z ∂(fullAreaUpstairsKernel (Γ ω)), contourTime (ω,z) =
      readout (projection (Γ ω).val z)) →
    (∀ v ∈ completed, ∀ᵐ z ∂triangleProbability,
      readout (projection (Γ ω).val (R.geometry.atlas.chart v • z.val)) ∈ Icc s u) →
    ((2 * (tree ω).val.1.numLeaves : ℕ) : ℝ≥0∞)⁻¹ * (completed.card : ℝ≥0∞) ≤
      fullAreaContourTimeKernel Γ hΓ contourTime ω (Icc s u) := by
  intro Γ hΓ R readout hReadout hUpstairs hIncluded
  rw [fullAreaContourTimeKernel_eq_map_areaRootLaw Γ hΓ contourTime hContour ω
    readout hReadout hUpstairs]
  exact normalized_contour_law_apply_ge_completed_triangles (tree ω).val R completed s u
    readout hReadout hIncluded

/-- The quantitative original count is ready for the raw area-time bound.
The remaining input specifies the physical incidence of each fully visited
triangle in the same original contour readout. -/
theorem strict_fullAreaContourTimeKernel_quantitative_of_radius_two_incidence {Ω : Type*}
    [MeasurableSpace Ω] (F : ClassicalFiniteGeometrySource)
    (tree : Ω → StrictFiniteTree 0) (hGroup : Measurable (fun w => finiteCofiniteGroup F (tree w)))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) (ω : Ω) (s u : I) :
    let Γ := fun w => finiteCofiniteGroup F (tree w)
    let hΓ : Measurable Γ := hGroup
    let t := (tree ω).val
    let R := F.realize (tree ω)
    ∀ (readout : OrbitSurface (Γ ω).val → I), Measurable readout →
      (∀ᵐ z ∂(fullAreaUpstairsKernel (Γ ω)), contourTime (ω,z) =
        readout (projection (Γ ω).val z)) →
      (∀ v : Vertex (.inl t),
        (∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e → finiteContourEdgeFullyVisited t e s u) →
        ∀ᵐ z ∂triangleProbability,
          readout (projection (Γ ω).val (R.geometry.atlas.chart v • z.val)) ∈ Icc s u) →
      ∃ count : ℕ,
        2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
          (count:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
        ((2 * t.1.numLeaves : ℕ) : ℝ≥0∞)⁻¹ * (count:ℝ≥0∞) ≤
          fullAreaContourTimeKernel Γ hΓ contourTime ω (Icc s u) := by
  intro Γ hΓ t R readout hRead hUp hIncidence
  obtain ⟨G,hCard,hVisit⟩ := finiteContour_radius_two_complete_vertices t s u
  exact ⟨G.card,hCard,strict_fullAreaContourTimeKernel_apply_ge_completed_triangles F tree hGroup
    contourTime hContour ω G s u readout hRead hUp
      (fun v hv => hIncidence v (hVisit v hv))⟩

end WP.V5.Brownian.BC
