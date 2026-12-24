import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryConditionalMean.MeanDefinitions

/-! Actual conditional first moment: row integrability almost everywhere,
mean function integrability and its genuine zero stationary expectation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryConditionalMean
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryLabelMean StationaryLabelL2

lemma actual_step_rows_integrable : ∀ᵐ θ ∂actualStationaryMeasure,
    Integrable stepLabelIncrement (actualStepKernel θ) :=
  (Measure.integrable_comp_iff actual_full_step_increment_centered.1.aestronglyMeasurable).mp
    actual_full_step_increment_centered.1 |>.1

lemma conditionalMean_integrable : Integrable conditionalMean actualStationaryMeasure := by
  have hi := (Measure.integrable_comp_iff actual_full_step_increment_centered.1.aestronglyMeasurable).mp
    actual_full_step_increment_centered.1 |>.2
  exact hi.mono' conditionalMean_stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun _ => norm_integral_le_integral_norm _))

/-- The source m(theta) has zero expectation under the SAME actual stationary
angle law; row integrability is proved, not required as an interface field. -/
theorem actual_conditionalMean_centered :
    Integrable conditionalMean actualStationaryMeasure ∧
      (∫ θ, conditionalMean θ ∂actualStationaryMeasure)=0 := by
  refine ⟨conditionalMean_integrable,?_⟩
  have hj : Integrable (fun p : SpineType×SpineStep => stepLabelIncrement p.2) parentStepLaw :=
    (Measure.integrable_compProd_snd_iff actual_full_step_increment_centered.1.aestronglyMeasurable).mpr
      actual_full_step_increment_centered.1
  calc
    _ = ∫ p : SpineType×SpineStep, stepLabelIncrement p.2 ∂parentStepLaw :=
      (Measure.integral_compProd hj).symm
    _ = ∫ s, stepLabelIncrement s ∂stationaryStepLaw := by
      rw [←parentStepLaw_snd,
        integral_map measurable_snd.aemeasurable measurable_actual_step_increment.aestronglyMeasurable]
    _ = 0 := actual_full_step_increment_centered.2

end WP.V5.Brownian.BC.StationaryConditionalMean
