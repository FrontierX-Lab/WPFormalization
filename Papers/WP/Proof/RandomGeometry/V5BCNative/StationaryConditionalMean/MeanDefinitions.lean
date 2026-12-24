import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.ActualMoment
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Literal conditional kernel integrals on the existing actual angle type.
No conditional-moment or desired limiting law is a data field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryConditionalMean
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryLabelMean StationaryLabelL2

def conditionalMean (θ : SpineType) : ℝ := ∫ s, stepLabelIncrement s ∂actualStepKernel θ

def conditionalSecondMoment (θ : SpineType) : ℝ := ∫ s, (stepLabelIncrement s)^2 ∂actualStepKernel θ

def parentStepLaw : Measure (SpineType×SpineStep) := actualStationaryMeasure ⊗ₘ actualStepKernel

lemma parentStepLaw_probability : IsProbabilityMeasure parentStepLaw := by
  unfold parentStepLaw
  infer_instance

lemma parentStepLaw_snd : parentStepLaw.map Prod.snd=stationaryStepLaw :=
  Measure.snd_compProd actualStationaryMeasure actualStepKernel

lemma conditionalMean_stronglyMeasurable : StronglyMeasurable conditionalMean :=
  measurable_actual_step_increment.stronglyMeasurable.integral_kernel

lemma conditionalSecondMoment_stronglyMeasurable : StronglyMeasurable conditionalSecondMoment :=
  (measurable_actual_step_increment.pow_const 2).stronglyMeasurable.integral_kernel

lemma conditionalSecondMoment_nonneg (θ : SpineType) : 0≤conditionalSecondMoment θ :=
  integral_nonneg (fun _ => sq_nonneg _)

end WP.V5.Brownian.BC.StationaryConditionalMean
