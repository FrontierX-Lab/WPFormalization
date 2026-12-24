import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledSphere
import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer

/-! The full finite-sphere dilation matches every sampled contour root
on the original physical quotient, with the exact fourth-power area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.MeasuredReroot

open Set MeasureTheory WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper WP.V5.Brownian.TangentCoding
open scoped unitInterval NNReal ENNReal

def dilatedSphereAtContourTime (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : LifetimeLabelPaths) (t : I) : CompactPointedMeasured :=
  let T := (Λ:ℝ)^4
  let hT : 0 < T := pow_pos hΛ 4
  let e := dilatedPath T ((Λ:ℝ)^2) w.1
  let z := dilatedPath T Λ w.2
  let C := finiteCodePointedMeasured T hT.le e z (continuous_dilatedPath T Λ w.2 w.2.continuous)
  { C with root := finiteCodeProjection T e z (scaleFiniteTime T hT t) }

theorem measuredUnitSphereAt_rescale_any_root (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : LifetimeLabelPaths) (t : I) :
    compactGHPRescale Λ hΛ (Λ^4) (measuredUnitSphereAt w t) =
      toCompactGHP (dilatedSphereAtContourTime Λ hΛ w t) := by
  obtain ⟨ψ,hTime,hArea⟩ := dilated_finite_code_measured_isometry_at_all_times Λ hΛ
    w.1 w.2 w.1.continuous w.2.continuous
  change toCompactGHP (scaleCompact (contourProbabilityCarrier (w,t) unitTimeProbability) Λ hΛ (Λ^4)) =
    toCompactGHP (dilatedSphereAtContourTime Λ hΛ w t)
  refine Quot.sound ⟨ψ,hTime t,?_⟩
  change Measure.map ψ (((Λ^4 : ℝ≥0) : ℝ≥0∞) •
      (unitTimeProbability.map (unitContourProjection w)).toMeasure) = _
  rw [unitContourProjection_area w]
  exact hArea

/-- The same normalized coding time can be retained in the Borel joint
rescaling. The natural measure of the dilated space is the full duration,
and the root is at the actual multiplied time. -/
theorem measurable_dilatedSphereAtContourTime (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    Measurable (fun p : LifetimeLabelPaths × I => toCompactGHP (dilatedSphereAtContourTime Λ hΛ p.1 p.2)) := by
  let : MetricSpace CompactGHP := compactClassMetric
  have hScale : Measurable (compactGHPRescale Λ hΛ (Λ^4)) :=
    (compact_ghp_rescale_lipschitz Λ hΛ (Λ^4)).continuous.measurable
  have hRoot : (fun p : LifetimeLabelPaths × I =>
      toCompactGHP (dilatedSphereAtContourTime Λ hΛ p.1 p.2)) =
      compactGHPRescale Λ hΛ (Λ^4) ∘ (fun p => measuredUnitSphereAt p.1 p.2) := by
    funext p
    exact (measuredUnitSphereAt_rescale_any_root Λ hΛ p.1 p.2).symm
  rw [hRoot]
  exact hScale.comp measurable_measuredUnitSphereAt

end WP.V5.Brownian.MeasuredReroot
