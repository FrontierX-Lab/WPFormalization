import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartMartingale.PartialSums
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.Coboundary

/-! OWN expected-error transfer through the genuine finite fixed-start
measure bound. This does not transfer a nonconstant weak law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.FixedStartWhitt
open WP.Probability.SpineClassicalProposal
open Common SpineKernel StationaryPath StationaryMartingale StationaryMaximum FixedStartTail

lemma nonnegative_mean_zero_of_domination {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (c : ℝ) (hc : 0 ≤ c) (hdom : μ ≤ ENNReal.ofReal c • ν)
    (U : ℕ → Ω → ℝ) (hU : ∀ n, Integrable (U n) ν) (hU0 : ∀ n ω, 0 ≤ U n ω)
    (hmean : Tendsto (fun n => ∫ ω, U n ω ∂ν) atTop (𝓝 0)) :
    (∀ n, Integrable (U n) μ) ∧ Tendsto (fun n => ∫ ω, U n ω ∂μ) atTop (𝓝 0) := by
  refine ⟨fun n => ((hU n).smul_measure ENNReal.ofReal_ne_top).mono_measure hdom,?_⟩
  have hbound (n : ℕ) : (∫ ω, U n ω ∂μ) ≤ c*(∫ ω, U n ω ∂ν) := by
    calc
      _ ≤ ∫ ω, U n ω ∂(ENNReal.ofReal c • ν) := integral_mono_measure hdom
        (ae_of_all _ (hU0 n)) ((hU n).smul_measure ENNReal.ofReal_ne_top)
      _ = _ := by rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]
  apply squeeze_zero (fun n => integral_nonneg (hU0 n)) hbound
  simpa only [mul_zero] using hmean.const_mul c

lemma scaledMaxJump_nonneg_actual (g : SpineType → ℝ) (n : ℕ) (T : ℝ) (ω : Trajectory) :
    0 ≤ scaledMaxJump (pathIncrement g) n T ω := by
  rw [scaledMaxJump_eq_maxAbs]
  exact div_nonneg (maxAbs_nonneg _ _) (Real.sqrt_nonneg _)

theorem actual_post_first_maximum_jump (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n, Integrable (scaledMaxJump (pathIncrement g) n T) (postFirstRawLaw θ)) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump (pathIncrement g) n T ω ∂postFirstRawLaw θ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hdom⟩ := actual_post_first_path_dominated
  have h := actual_expected_maximum_jump g hg hL2 T hT
  exact nonnegative_mean_zero_of_domination (postFirstRawLaw θ) stationaryRawLaw (C/H θ.val)
    (div_nonneg hC.le (NativePrefixUniform.H_pos_valid θ).le) (hdom θ)
    (fun n => scaledMaxJump (pathIncrement g) n T) h.1
    (fun n ω => scaledMaxJump_nonneg_actual g n T ω) h.2

theorem actual_post_first_uniform_coboundary (θ : SpineType) (g : SpineType → ℝ)
    (hg : Measurable g) (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n, Integrable (uniformCoboundary g n T) (postFirstRawLaw θ)) ∧
    Tendsto (fun n => ∫ ω, uniformCoboundary g n T ω ∂postFirstRawLaw θ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hdom⟩ := actual_post_first_path_dominated
  have h := actual_uniform_coboundary_vanish g hg hL2 T hT
  exact nonnegative_mean_zero_of_domination (postFirstRawLaw θ) stationaryRawLaw (C/H θ.val)
    (div_nonneg hC.le (NativePrefixUniform.H_pos_valid θ).le) (hdom θ)
    (fun n => uniformCoboundary g n T) h.1 (fun n ω => uniformCoboundary_nonneg g n T ω) h.2

end WP.V5.Brownian.BC.FixedStartWhitt
