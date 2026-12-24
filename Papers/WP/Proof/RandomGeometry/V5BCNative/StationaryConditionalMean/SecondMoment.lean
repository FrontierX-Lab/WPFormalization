import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryConditionalMean.FirstMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Genuine Jensen verification of the actual source conditional mean in
L2(nu). No conditional-moment or Poisson-corrector conclusion is a premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryConditionalMean
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryLabelMean StationaryLabelL2

lemma actual_step_rows_square_integrable : ∀ᵐ θ ∂actualStationaryMeasure,
    Integrable (fun s => (stepLabelIncrement s)^2) (actualStepKernel θ) :=
  (Measure.integrable_comp_iff actual_full_step_increment_square_integrable.aestronglyMeasurable).mp
    actual_full_step_increment_square_integrable |>.1

lemma conditionalSecondMoment_integrable :
    Integrable conditionalSecondMoment actualStationaryMeasure := by
  have hi := (Measure.integrable_comp_iff actual_full_step_increment_square_integrable.aestronglyMeasurable).mp
    actual_full_step_increment_square_integrable |>.2
  apply hi.congr
  exact Filter.Eventually.of_forall (fun θ => integral_congr_ae
    (Filter.Eventually.of_forall (fun s => by
      change ‖(stepLabelIncrement s)^2‖=(stepLabelIncrement s)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])))

lemma actual_conditionalMean_square_le : ∀ᵐ θ ∂actualStationaryMeasure,
    (conditionalMean θ)^2≤conditionalSecondMoment θ := by
  filter_upwards [actual_step_rows_integrable,actual_step_rows_square_integrable] with θ hθ hsθ
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^2) := (even_two : Even (2 : ℕ)).convexOn_pow
  exact hc.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => mem_univ _)) hθ hsθ

lemma conditionalMean_square_integrable :
    Integrable (fun θ => (conditionalMean θ)^2) actualStationaryMeasure := by
  refine conditionalSecondMoment_integrable.mono'
    (conditionalMean_stronglyMeasurable.measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [actual_conditionalMean_square_le] with θ hθ
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hθ

theorem actual_conditionalMean_centered_L2 :
    MemLp conditionalMean 2 actualStationaryMeasure ∧
      (∫ θ, conditionalMean θ ∂actualStationaryMeasure)=0 :=
  ⟨(memLp_two_iff_integrable_sq conditionalMean_stronglyMeasurable.aestronglyMeasurable).mpr
    conditionalMean_square_integrable,actual_conditionalMean_centered.2⟩

/-- Finite actual L2 control, with the same source and genuine whole-step
second moment; useful for the actual Poisson-corrector input. -/
theorem actual_conditionalMean_secondMoment_bound :
    (∫ θ, (conditionalMean θ)^2 ∂actualStationaryMeasure)≤
      ∫ s, (stepLabelIncrement s)^2 ∂stationaryStepLaw := by
  have hb := integral_mono_ae conditionalMean_square_integrable conditionalSecondMoment_integrable
    actual_conditionalMean_square_le
  have hj : Integrable (fun p : SpineType×SpineStep => (stepLabelIncrement p.2)^2) parentStepLaw :=
    (Measure.integrable_compProd_snd_iff actual_full_step_increment_square_integrable.aestronglyMeasurable).mpr
      actual_full_step_increment_square_integrable
  calc
    _ ≤ ∫ θ, conditionalSecondMoment θ ∂actualStationaryMeasure := hb
    _ = ∫ p : SpineType×SpineStep, (stepLabelIncrement p.2)^2 ∂parentStepLaw :=
      (Measure.integral_compProd hj).symm
    _ = _ := by
      rw [←parentStepLaw_snd,integral_map measurable_snd.aemeasurable
        (measurable_actual_step_increment.pow_const 2).aestronglyMeasurable]

end WP.V5.Brownian.BC.StationaryConditionalMean
