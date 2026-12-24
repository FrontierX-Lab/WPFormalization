import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereOriginalReadout
import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal unitInterval

namespace WP.V5.Brownian

open WP.V5.Brownian.MeasuredReroot WP.V5.Brownian.TangentCoding

/-- The original scaled rooted sphere readout has the same root and
physical area as the rescaled unscaled Borel contour readout. -/
theorem originalMeasuredSphereLimitAt_eq_rescale (c : ℝ) (hc : 0 < c)
    (w : LifetimeLabelPaths) (t : I) :
    toCompactGHP (originalMeasuredSphereLimitAt c hc w t) =
      compactGHPRescale c hc 1 (measuredUnitSphereAt w t) := by
  let X := (originalMeasuredSphereLimitAt c hc w t).toPointedMeasured
  let Y := (scaleCompact (unitContourCarrier (w,t)) c hc 1).toPointedMeasured
  change toCompactGHP (originalMeasuredSphereLimitAt c hc w t) =
    toCompactGHP (scaleCompact (unitContourCarrier (w,t)) c hc 1)
  apply Quot.sound
  let e : X ≃ Y := Equiv.refl (FiniteCodeSpace 1 w.1 w.2)
  have he : @Isometry X Y X.metric.toEMetricSpace.toPseudoEMetricSpace
      Y.metric.toEMetricSpace.toPseudoEMetricSpace (fun x => e x) :=
    @Isometry.of_dist_eq X Y X.metric.toPseudoMetricSpace Y.metric.toPseudoMetricSpace
      (fun x => e x) (fun _ _ => rfl)
  refine ⟨⟨e,he⟩,rfl,?_⟩
  change Measure.map (id : X → X) X.measure = Y.measure
  rw [Measure.map_id]
  change (1 : ℝ≥0∞) • finiteCodeVolume 1 zero_le_one w.1 w.2 =
    (1 : ℝ≥0∞) • (ProbabilityMeasure.map (⟨volume,inferInstance⟩ : ProbabilityMeasure I)
      (unitContourProjection w)).toMeasure
  congr 1
  exact (unitContourProjection_area w).symm

/-- Jointly Borel original compact GHP readout, with an arbitrary original
positive distance scale and the actual natural area and contour root. -/
theorem measurable_originalMeasuredSphereLimitAt (c : ℝ) (hc : 0 < c) :
    Measurable (fun p : LifetimeLabelPaths × I => toCompactGHP
      (originalMeasuredSphereLimitAt c hc p.1 p.2)) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  simp_rw [originalMeasuredSphereLimitAt_eq_rescale c hc]
  exact (compact_ghp_rescale_lipschitz c hc 1).continuous.measurable.comp
    measurable_measuredUnitSphereAt

end WP.V5.Brownian
