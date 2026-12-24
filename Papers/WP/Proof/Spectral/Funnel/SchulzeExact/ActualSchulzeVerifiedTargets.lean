import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndWindowCompleteTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenWindowTargetGlue

/-! The original observed Green windows supply both frozen Schulze conclusions. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

/-- Joint continuity and the full small-mode regularization for the original source family. -/
theorem schulze_actual_targets (F : NormalSourceFamily) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F :=
  schulze_targets_of_actual_window_end_traces F (fun w hw _ u hu huP s₀ =>
    actual_original_end_traces_cover_all_waists w hw u hu huP s₀)

end WP.V5.Spectral.SchulzeExact
