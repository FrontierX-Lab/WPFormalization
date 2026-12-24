import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Spaces
import Papers.WP.Proof.Probability.V5SpineClassical.StationaryTrajectory

/-! Actual stationary IT law using the original full Source38 future. No
stationary-path, ergodic, variance or limit conclusion is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryPath
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open WP.Probability.SpineClassicalProposal

/-- Standard totalization of IT, with probability evidence separated from DATA.
At every actual input the Markov branch is genuinely proved below. -/
def checkedTrajectoryLaw (μ : Measure SpineStep)
    (κ : (n : ℕ) → Kernel (Finset.Iic n → SpineStep) SpineStep) : Measure Trajectory := by
  classical
  exact if h : ∀ n, IsMarkovKernel (κ n) then
    letI : ∀ n, IsMarkovKernel (κ n) := h
    Kernel.trajMeasure μ κ
  else 0

lemma checkedTrajectoryLaw_eq (μ : Measure SpineStep)
    (κ : (n : ℕ) → Kernel (Finset.Iic n → SpineStep) SpineStep)
    [h : ∀ n, IsMarkovKernel (κ n)] :
    checkedTrajectoryLaw μ κ=Kernel.trajMeasure μ κ := by
  simp only [checkedTrajectoryLaw,dite_eq_left h]

def stationaryRawLaw : Measure Trajectory :=
  checkedTrajectoryLaw stationaryStepLaw SourceConstruction.historyKernel

instance stationaryRawLaw_probability : IsProbabilityMeasure stationaryRawLaw := by
  let := stationaryStepLaw_probability
  rw [stationaryRawLaw,checkedTrajectoryLaw_eq]
  infer_instance

lemma original_future_eq_stationary_history :
    SourceConstruction.historyKernel=stationaryHistoryKernel fullStepKernel := by
  funext n
  exact original_historyKernel_eq n

/-- Shift preservation of the original full-state law follows directly
from the actual homogeneous trajectory and the invariant initial law. -/
theorem actual_stationary_raw_shift_preserving :
    MeasurePreserving leftShift stationaryRawLaw stationaryRawLaw := by
  rw [stationaryRawLaw, checkedTrajectoryLaw_eq]
  simpa only [original_future_eq_stationary_history] using
    WP.Probability.SpineClassical.stationary_trajMeasure_shift_preserving
      fullStepKernel stationaryStepLaw actual_fullStepKernel_invariant

/-- Genuine finite-step criterion on the same complete-state chain. -/
theorem actual_stationary_raw_ergodic : Ergodic leftShift stationaryRawLaw := by
  let := stationaryStepLaw_probability
  obtain ⟨ε,hε,hε1,hminor⟩ := actual_fullStepKernel_two_step_doeblin
  have h := WP.Probability.SpineClassical.classical_doeblin_shift_ergodic
    stationaryStepLaw fullStepKernel actual_fullStepKernel_invariant
    2 (by norm_num) ε hε hε1 hminor
  rw [stationaryRawLaw,checkedTrajectoryLaw_eq]
  simpa only [original_future_eq_stationary_history] using h

end WP.V5.Brownian.BC.StationaryPath
