import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.NextMarginal
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.RawTrajectory

/-! The actual whole-step chain: every new step uses the SAME full kernel at
the previous continuation angle. No tree, Bool orientation or label is erased
from the state, and no invariant/ergodic/limit property is a field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryFullStep
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryNoncoboundary

def fullStepKernel : Kernel SpineStep SpineStep := actualStepKernel.comap nextAngle measurable_nextAngle

instance fullStepKernel_markov : IsMarkovKernel fullStepKernel := by
  unfold fullStepKernel
  infer_instance

lemma fullStepKernel_apply (s : SpineStep) : fullStepKernel s=actualStepKernel (nextAngle s) := rfl

lemma fullStepKernel_comp (μ : Measure SpineStep) :
    fullStepKernel ∘ₘ μ=actualStepKernel ∘ₘ (μ.map nextAngle) := by
  ext A hA
  rw [Measure.bind_apply hA fullStepKernel.aemeasurable,
    Measure.bind_apply hA actualStepKernel.aemeasurable,
    lintegral_map (f:=fun θ : SpineType => actualStepKernel θ A)
      ((Measure.measurable_coe hA).comp actualStepKernel.measurable) measurable_nextAngle]
  rfl

/-- This is precisely the original genuine Source38 future kernel, including
all full side trees and both orientations; the initial theta remains external. -/
lemma original_historyKernel_eq (n : ℕ) :
    SourceConstruction.historyKernel n=
      fullStepKernel.comap (fun p : Finset.Iic n → SpineStep => p ⟨n,by simp⟩)
        (measurable_pi_apply _) := by
  apply Kernel.ext
  intro p
  rfl

end WP.V5.Brownian.BC.StationaryFullStep
