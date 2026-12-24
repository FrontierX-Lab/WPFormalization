import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMartingale.PartialSums
import Papers.WP.Proof.Probability.V5SpineStepPath.Measurability

/-! The ORIGINAL Common.trajectoryLabel, not a replacement label process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryRawAdapter
open Common SpineKernel StationaryLabelPair StationaryLabelL2 StationaryPath StationaryMartingale
open WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

def rawIncrement (i : ℕ) (ω : Trajectory) : ℝ := stepLabelIncrement (ω i)
lemma measurable_rawIncrement (i : ℕ) : Measurable (rawIncrement i) :=
  measurable_actual_step_increment.comp (measurable_pi_apply i)
def rawLabelPath (n : ℕ) (ω : Trajectory) : Path := stepPath rawIncrement n ω
lemma measurable_rawLabelPath (n : ℕ) : Measurable (rawLabelPath n) :=
  measurable_stepPath rawIncrement measurable_rawIncrement n

lemma rawLabelPath_val (n : ℕ) (ω : Trajectory) (t : Time) :
    (rawLabelPath n ω).val t=
      trajectoryLabel ω ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊/Real.sqrt ((n+1 : ℕ) : ℝ) := by
  rw [rawLabelPath,stepPath_val]
  rfl

/-- Exact whole-Path shift law, from true stationary preservation. This is
not an assumption of independence or only an equality of scalar marginals. -/
theorem actual_stationary_raw_shift_law (n : ℕ) :
    stationaryRawLaw.map (fun ω => rawLabelPath n (leftShift ω))=
      stationaryRawLaw.map (rawLabelPath n) := by
  calc
    _ = (stationaryRawLaw.map leftShift).map (rawLabelPath n) :=
      (Measure.map_map (measurable_rawLabelPath n) actual_stationary_raw_shift_preserving.measurable).symm
    _ = _ := by rw [actual_stationary_raw_shift_preserving.map_eq]

end WP.V5.Brownian.BC.StationaryRawAdapter
