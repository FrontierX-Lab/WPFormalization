import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartWhitt.Corrected
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawAdapter.Comparison

/-! Genuine original raw-label increment maxima; not corrected increments
or an asserted moment/limit field. Whole complete-state marginals are used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.FixedStartRaw
open Common SpineKernel StationaryPath StationaryLabelPair StationaryLabelL2
open StationaryMaximum StationaryRawAdapter FixedStartWhitt FixedStartTail
open WP.Probability.SpineClassicalProposal

lemma actual_raw_increment_square_integrable (i : ℕ) :
    Integrable (fun ω => (rawIncrement i ω)^2) stationaryRawLaw := by
  have hi : Integrable (fun s : SpineStep => (stepLabelIncrement s)^2)
      (stationaryRawLaw.map (fun ω => ω i)) := by
    rw [actual_stationary_full_step_marginal]
    exact actual_full_step_increment_square_integrable
  exact (integrable_map_measure (measurable_actual_step_increment.pow_const 2).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hi

lemma actual_raw_increment_identical_law (i : ℕ) :
    stationaryRawLaw.map (rawIncrement i)=stationaryRawLaw.map (rawIncrement 0) := by
  calc
    _ = (stationaryRawLaw.map (fun ω => ω i)).map stepLabelIncrement :=
      (Measure.map_map measurable_actual_step_increment (measurable_pi_apply i)).symm
    _ = stationaryStepLaw.map stepLabelIncrement := by rw [actual_stationary_full_step_marginal]
    _ = (stationaryRawLaw.map (fun ω => ω 0)).map stepLabelIncrement := by
      rw [actual_stationary_full_step_marginal]
    _ = _ := Measure.map_map measurable_actual_step_increment (measurable_pi_apply 0)

lemma actual_raw_maximum_nonneg (n : ℕ) (T : ℝ) (ω : Trajectory) :
    0 ≤ scaledMaxJump rawIncrement n T ω := by
  rw [scaledMaxJump_eq_maxAbs]
  exact div_nonneg (maxAbs_nonneg _ _) (Real.sqrt_nonneg _)

theorem actual_stationary_raw_maximum (T : ℝ) (hT : 0 ≤ T) :
    (∀ n, Integrable (scaledMaxJump rawIncrement n T) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump rawIncrement n T ω ∂stationaryRawLaw) atTop (𝓝 0) := by
  refine ⟨fun n => ?_,?_⟩
  · simpa only [←scaledMaxJump_eq_maxAbs] using
      (maxAbs_integrable stationaryRawLaw rawIncrement measurable_rawIncrement
        actual_raw_increment_square_integrable ⌊((n+1 : ℕ) : ℝ)*T⌋₊).div_const (Real.sqrt ((n+1 : ℕ) : ℝ))
  · simpa only [←scaledMaxJump_eq_maxAbs] using
      normalized_maximum_mean_tendsto stationaryRawLaw rawIncrement measurable_rawIncrement
        actual_raw_increment_square_integrable actual_raw_increment_identical_law T hT

theorem actual_post_first_raw_maximum (θ : SpineType) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n, Integrable (scaledMaxJump rawIncrement n T) (postFirstRawLaw θ)) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump rawIncrement n T ω ∂postFirstRawLaw θ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hdom⟩ := actual_post_first_path_dominated
  have h := actual_stationary_raw_maximum T hT
  exact nonnegative_mean_zero_of_domination (postFirstRawLaw θ) stationaryRawLaw (C/H θ.val)
    (div_nonneg hC.le (NativePrefixUniform.H_pos_valid θ).le) (hdom θ)
    (fun n => scaledMaxJump rawIncrement n T) h.1 (fun n ω => actual_raw_maximum_nonneg n T ω) h.2

end WP.V5.Brownian.BC.FixedStartRaw
