import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledPlane
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.Truncation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteBallReadout

/-! The proper original plane class and its measured scaling law are read
from the same two original paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped NNReal ENNReal Topology

namespace WP.V5.Brownian.TangentCoding
open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

/-- The whole proper class is the limit of its measured compact balls. -/
theorem measurable_proper_of_ball_classes {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ProperPointedMeasured)
    (hBall : ∀ n : ℕ, Measurable (fun w => compactBallGHP (Y w) (n : ℝ≥0))) :
    Measurable (fun w => toProperGHP (Y w)) := by
  let F (n : ℕ) (w : Ω) := compactToProperClass (compactBallGHP (Y w) (n : ℝ≥0))
  let _ : MetricSpace ProperGHP := properClassMetric
  have hF (n : ℕ) : Measurable (F n) := measurable_compactToProperClass.comp (hBall n)
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro w
  have hUpper (n : ℕ) :
      dist (F n w) (toProperGHP (Y w)) ≤ Real.exp (-(n : ℝ)) := by
    change localGHPDistance (toProperGHP (((Y w).closedBall (n : ℝ≥0)).toProper))
      (toProperGHP (Y w)) ≤ Real.exp (-(n : ℝ))
    rw [ProperGluing.localGHP_metric_axioms_proved.2.1,
      ProperZero.properGHP_representative_inf_eq]
    exact (ProperTruncation.localGHP_ball_truncation_proved (Y w) (n : ℝ≥0)).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hDecay : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hDecay.eventually (gt_mem_nhds hε)] with n hn
  exact (hUpper n).trans_lt hn

/-- The actual infinite plane is the limit of its own compact measured
balls. This gives a Borel law of the entire proper class. -/
theorem measurable_nonnegative_labelledPlane_proper :
    Measurable (fun w : NonnegativeProperPlanePaths => toProperGHP (labelledPlane w.val)) :=
  measurable_proper_of_ball_classes _ (fun n => measurable_nonnegative_labelledPlane_closedBall n)

/-- The entire original scaled finite code also has its proper measured law
with the same closed-ball observations. -/
theorem measurable_scaledUnitSphere_proper (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)) :
    Measurable (fun w : LifetimeLabelPaths => toProperGHP (scaledUnitSphere Λ hΛ w)) :=
  measurable_proper_of_ball_classes _ (fun n => measurable_scaledUnitSphere_closedBall Λ n hΛ)

/-- The original dilation acts on both the metric and the full natural
volume of the exact same coded plane. -/
theorem labelledPlane_proper_class_dilation (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (w : NonnegativeProperPlanePaths) :
    toProperGHP (scaleProper Λ hΛ (Λ^4) (labelledPlane w.val)) =
      toProperGHP (labelledPlane (dilatedProperPlane Λ hΛ w).val) :=
  Quot.sound (dilated_plane_code_rooted_measured_isometry Λ hΛ w)

/-- A scale-invariant law of the actual paths yields the literal measured
self-similarity of the full proper plane class. -/
theorem labelledPlane_proper_law_scaled (μ : Measure NonnegativeProperPlanePaths)
    (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (hScale : μ.map (dilatedProperPlane Λ hΛ) = μ) :
    μ.map (fun w => toProperGHP (scaleProper Λ hΛ (Λ^4) (labelledPlane w.val))) =
      μ.map (fun w => toProperGHP (labelledPlane w.val)) := by
  let read (w : NonnegativeProperPlanePaths) := toProperGHP (labelledPlane w.val)
  have hr : Measurable read := measurable_nonnegative_labelledPlane_proper
  have he : (fun w => toProperGHP (scaleProper Λ hΛ (Λ^4) (labelledPlane w.val))) =
      read ∘ dilatedProperPlane Λ hΛ := funext (labelledPlane_proper_class_dilation Λ hΛ)
  rw [he,← Measure.map_map hr (measurable_dilatedProperPlane Λ hΛ),hScale]

end WP.V5.Brownian.TangentCoding
