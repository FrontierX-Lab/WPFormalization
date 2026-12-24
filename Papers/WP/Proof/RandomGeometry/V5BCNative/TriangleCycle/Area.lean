import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.TriangleRegion

/-! The SAME Poincare area restricted to the SAME ideal triangle is
preserved by the literal triangle cycle. No alternative area measure or
new geometry Source is introduced. -/
noncomputable section
open scoped UpperHalfPlane
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry

theorem measurable_triangleCycle : Measurable triangleCycle := triangleCycle_isometry.continuous.measurable

theorem planeTriangleCycle_restricted_measurePreserving :
    MeasurePreserving planeTriangleCycle (volume.restrict triangleRegion) (volume.restrict triangleRegion) := by
  refine ⟨planeTriangleCycle_measurePreserving.measurable,?_⟩
  have h := Measure.restrict_map planeTriangleCycle_measurePreserving.measurable triangleRegion_measurable
    (μ := (volume : Measure ℍ))
  rw [planeTriangleCycle_measurePreserving.map_eq,planeTriangleCycle_region_preimage] at h
  exact h.symm

theorem triangleArea_coe_map : triangleArea.map (Subtype.val : Triangle → ℍ) =
    volume.restrict triangleRegion := by
  have he : MeasurableEmbedding (Subtype.val : Triangle → ℍ) :=
    MeasurableEmbedding.subtype_coe triangleRegion_measurable
  have hr : range (Subtype.val : Triangle → ℍ) = triangleRegion := Subtype.range_coe
  exact (he.map_comap volume).trans (congrArg (fun s => (volume : Measure ℍ).restrict s) hr)

theorem triangleCycle_measurePreserving : MeasurePreserving triangleCycle triangleArea triangleArea := by
  refine ⟨measurable_triangleCycle,?_⟩
  have he : MeasurableEmbedding (Subtype.val : Triangle → ℍ) :=
    MeasurableEmbedding.subtype_coe triangleRegion_measurable
  apply he.map_injective
  rw [Measure.map_map he.measurable measurable_triangleCycle]
  change triangleArea.map (planeTriangleCycle ∘ (Subtype.val : Triangle → ℍ)) = triangleArea.map Subtype.val
  rw [← Measure.map_map planeTriangleCycle_measurePreserving.measurable he.measurable,
    triangleArea_coe_map,planeTriangleCycle_restricted_measurePreserving.map_eq]

theorem triangleCycle_probability_measurePreserving :
    MeasurePreserving triangleCycle triangleProbability triangleProbability := by
  refine ⟨measurable_triangleCycle,?_⟩
  rw [triangleProbability,Measure.map_smul _ measurable_triangleCycle.aemeasurable,
    triangleCycle_measurePreserving.map_eq]

end WP.V5.Brownian.BC.CyclicReroot
