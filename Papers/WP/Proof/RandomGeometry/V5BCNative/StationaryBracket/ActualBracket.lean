import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.RangeAverage
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget

/-! Actual optional bracket from the corrected whole-step path, N=n+1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryBracket
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryPath
open StationaryConditionalMean WP.Probability.SpineClassicalProposal

def stationaryVariance (g : SpineType → ℝ) : ℝ :=
  ∫ p, (correctedIncrement g p)^2 ∂parentStepLaw

lemma actual_stationaryVariance_pos (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) : 0 < stationaryVariance g :=
  actual_corrected_second_moment_pos g hg hL2

lemma measurable_actual_bracket (g : SpineType → ℝ) (hg : Measurable g) (n : ℕ) (t : ℝ) :
    Measurable (scaledBracket (pathIncrement g) n t) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact ((measurable_chainIncrement g hg).comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))).pow_const 2

theorem actual_optional_bracket_ae (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0≤t) :
    ∀ᵐ ω ∂stationaryRawLaw,
      Tendsto (fun n => scaledBracket (pathIncrement g) n t ω)
        atTop (𝓝 (t*stationaryVariance g)) := by
  let Y : Trajectory → ℝ := fun ω => (pathIncrement g 0 ω)^2
  have hmY : Measurable Y := ((measurable_chainIncrement g hg).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).pow_const 2
  have hiY : Integrable Y stationaryRawLaw :=
    (memLp_two_iff_integrable_sq (show AEStronglyMeasurable (pathIncrement g 0) stationaryRawLaw from
      ((measurable_chainIncrement g hg).comp
        ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).aestronglyMeasurable)).mp
      (actual_path_increment_memLp g hg hL2 0)
  have ha := range_scaled_average stationaryRawLaw leftShift actual_stationary_raw_ergodic Y hmY hiY t ht
  have he (i : ℕ) (ω : Trajectory) : Y ((leftShift^[i]) ω)=(pathIncrement g i ω)^2 := by
    simp only [Y,pathIncrement,leftShift_iterate_eval,Nat.zero_add,Nat.one_add]
  have hI : (∫ ω, Y ω ∂stationaryRawLaw)=stationaryVariance g := actual_path_square_integral g hg 0
  filter_upwards [ha] with ω hω
  have hs := hω.comp (tendsto_add_atTop_nat 1)
  simpa only [scaledBracket,Function.comp_def,he,hI] using hs

end WP.V5.Brownian.BC.StationaryBracket
