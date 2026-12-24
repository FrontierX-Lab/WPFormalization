import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelMean.LogL1

/-! The actual stationary full-step label increment has a genuine finite,
zero expectation. This verifies the source mean-zero clause on actual laws;
no L2, corrector, martingale or FCLT conclusion is smuggled into a premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryLabelMean
open Common StationaryLabelPair

lemma measurable_pair_increment : Measurable (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) := by
  unfold leftLabelIncrement
  exact (Real.measurable_log.comp
    ((Real.continuous_sin.measurable.comp measurable_fst).div
      (Real.continuous_sin.measurable.comp (measurable_fst.add measurable_snd)))).const_mul 2

theorem actual_label_increment_centered :
    Integrable (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) stationaryLabelLaw ∧
      (∫ ab : ℝ×ℝ, leftLabelIncrement ab.1 ab.2 ∂stationaryLabelLaw)=0 := by
  refine ⟨actual_label_increment_integrable,?_⟩
  have he : (fun ab : ℝ×ℝ => leftLabelIncrement (reflectPair ab).1 (reflectPair ab).2) =ᵐ[
      stationaryLabelLaw] (fun ab => -leftLabelIncrement ab.1 ab.2) := by
    filter_upwards [actual_pair_strict_support] with ab h
    exact actual_increment_reflection ab.1 ab.2 h.1 h.2.1 h.2.2
  have hi := actual_pair_reflection.integral_comp measurableEmbedding_reflectPair
    (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2)
  rw [integral_congr_ae he,integral_neg] at hi
  linarith

/-- The marginal is still the original FULL step, including side tree and
Bool directions. Only the label observable is evaluated. -/
theorem actual_full_step_increment_centered :
    Integrable stepLabelIncrement stationaryStepLaw ∧
      (∫ s, stepLabelIncrement s ∂stationaryStepLaw)=0 := by
  have hp : Integrable (fun s : SpineStep => leftLabelIncrement (labelPair s).1 (labelPair s).2)
      stationaryStepLaw := by
    exact (integrable_map_measure measurable_pair_increment.aestronglyMeasurable
      measurable_labelPair.aemeasurable).mp actual_label_increment_integrable
  refine ⟨hp.congr (Filter.Eventually.of_forall (fun s => (actual_step_increment_pair s).symm)),?_⟩
  calc
    _ = ∫ s : SpineStep, leftLabelIncrement (labelPair s).1 (labelPair s).2 ∂stationaryStepLaw :=
      integral_congr_ae (Filter.Eventually.of_forall actual_step_increment_pair)
    _ = ∫ ab : ℝ×ℝ, leftLabelIncrement ab.1 ab.2 ∂stationaryLabelLaw := by
      exact (integral_map measurable_labelPair.aemeasurable
        measurable_pair_increment.aestronglyMeasurable).symm
    _ = 0 := actual_label_increment_centered.2

end WP.V5.Brownian.BC.StationaryLabelMean
