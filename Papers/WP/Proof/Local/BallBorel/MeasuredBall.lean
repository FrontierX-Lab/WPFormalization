import Papers.WP.Proof.Local.BallBorel.NativeBall

/-! Full compact measured-isometry equality from equality of short
translations, for the original actual quotient-ball definitions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

theorem nativeBallCoverIsometry_area (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    letI := metricSpaceFromSpecification H (C.geometry H)
    letI := metricSpaceFromSpecification Gamma (C.geometry Gamma)
    ((area H).comap (Subtype.val : Metric.closedBall (root H) r → OrbitSurface H)).map
      (nativeBallCoverIsometry C H Gamma hHG r hshort) =
      (area Gamma).comap (Subtype.val : Metric.closedBall (root Gamma) r → OrbitSurface Gamma) := by
  let := metricSpaceFromSpecification H (C.geometry H)
  let := metricSpaceFromSpecification Gamma (C.geometry Gamma)
  have hEH : MeasurableEmbedding (nativeBallIsometry C H r) :=
    setCongrIsometry_measurableEmbedding (native_closedBall_eq H (C.geometry H) r)
  have hEG : MeasurableEmbedding (nativeBallIsometry C Gamma r) :=
    setCongrIsometry_measurableEmbedding (native_closedBall_eq Gamma (C.geometry Gamma) r)
  have hE : Measurable (nativeBallCoverIsometry C H Gamma hHG r hshort) :=
    ((measurable_subgroupProjection H Gamma hHG).comp measurable_subtype_coe).subtype_mk
  have hcomp : (nativeBallIsometry C Gamma r) ∘ (nativeBallCoverIsometry C H Gamma hHG r hshort) =
      (ballCoverMap H Gamma hHG r) ∘ (nativeBallIsometry C H r) := by
    funext x
    apply Subtype.ext
    rfl
  apply hEG.map_injective
  calc
    _ = ((area H).comap (Subtype.val : Metric.closedBall (root H) r → OrbitSurface H)).map
        ((nativeBallIsometry C Gamma r) ∘ (nativeBallCoverIsometry C H Gamma hHG r hshort)) :=
      Measure.map_map hEG.measurable hE
    _ = _ := by rw [hcomp]
    _ = (((area H).comap (Subtype.val : Metric.closedBall (root H) r → OrbitSurface H)).map
        (nativeBallIsometry C H r)).map (ballCoverMap H Gamma hHG r) :=
      (Measure.map_map (measurable_ballCoverMap H Gamma hHG r) hEH.measurable).symm
    _ = ambientBallArea Gamma r := by
      rw [nativeBallIsometry_measure, ballCoverMap_area C H Gamma hHG r hshort]
    _ = _ := (nativeBallIsometry_measure C Gamma r).symm

/-- Equality in full compact GHP classes, obtained by a whole-ball pointed
isometry preserving unnormalized physical area. No GP/support shortcut is used. -/
theorem quotientBall_eq_of_short_translations (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ≥0)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * (r : ℝ) → a ∈ H.val.group) :
    quotientBall C H r = quotientBall C Gamma r := by
  apply Quot.sound
  change RootedMeasuredIsometry
    (closedBallSpace (quotientPointed C H).toPointedMeasured r)
    (closedBallSpace (quotientPointed C Gamma).toPointedMeasured r)
  refine ⟨nativeBallCoverIsometry C H Gamma hHG (r : ℝ) hshort, ?_, ?_⟩
  · apply Subtype.ext
    rfl
  · exact nativeBallCoverIsometry_area C H Gamma hHG (r : ℝ) hshort

end WP.V5.Local.BallBorel
