import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryCorrectedFCLT.Witness
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.DiracLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.Coboundary
import Papers.WP.Proof.Probability.V5SpineStepPath.Measurability

/-! Every actual hypothesis of the approved generic Whitt type is supplied
by genuine own producers, on one and the same full-step path law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryCorrectedFCLT
open Common SpineKernel StationaryPath StationaryMartingale StationaryBracket StationaryMaximum
open WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

lemma actual_whitt_jump (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 < T) :
    (∀ n : ℕ, Integrable (scaledMaxJump (pathIncrement g) n T) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump (pathIncrement g) n T ω ∂stationaryRawLaw)
      atTop (𝓝 0) := actual_expected_maximum_jump g hg hL2 T (le_of_lt hT)

lemma actual_whitt_bracket (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (t : ℝ) (ht : 0 < t) :
    (∀ n : ℕ, AEMeasurable (scaledBracket (pathIncrement g) n t) stationaryRawLaw) ∧
    WP.Probability.LawConverges (fun _ : ℕ => stationaryRawLaw)
      (fun n => scaledBracket (pathIncrement g) n t)
      (Measure.dirac ()) (fun _ : Unit => (varianceScale g)^2*t) := by
  refine ⟨fun n => (measurable_actual_bracket g hg n t).aemeasurable,?_⟩
  simpa only [actual_varianceScale_sq g hg hL2] using
    actual_optional_bracket_law g hg hL2 t (le_of_lt ht)

lemma actual_corrected_path_measurable (g : SpineType → ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (stepPath (pathIncrement g) n) :=
  measurable_stepPath (pathIncrement g) (actual_increment_measurable g hg) n

end WP.V5.Brownian.BC.StationaryCorrectedFCLT
