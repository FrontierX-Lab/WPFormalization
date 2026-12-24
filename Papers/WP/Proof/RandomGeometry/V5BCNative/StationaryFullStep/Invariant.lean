import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryFullStep.Carrier

/-! Invariance of the SAME actual whole-step law, proved from the genuine
next-angle marginal and original invariant angle kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryFullStep
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryNoncoboundary

theorem actual_fullStepKernel_invariant : Kernel.Invariant fullStepKernel stationaryStepLaw := by
  change fullStepKernel ∘ₘ stationaryStepLaw=stationaryStepLaw
  rw [fullStepKernel_comp,stationary_step_nextAngle_map]
  rfl

lemma actual_fullStepKernel_square (s : SpineStep) :
    (fullStepKernel^2) s=actualStepKernel ∘ₘ actualSpineKernel (nextAngle s) := by
  rw [pow_two]
  change fullStepKernel ∘ₘ fullStepKernel s=_
  rw [fullStepKernel_comp,fullStepKernel_apply,actual_step_nextAngle_map]

end WP.V5.Brownian.BC.StationaryFullStep
