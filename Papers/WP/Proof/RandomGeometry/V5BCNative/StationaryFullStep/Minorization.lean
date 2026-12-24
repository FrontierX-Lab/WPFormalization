import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryFullStep.Invariant

/-! Actual two-step uniform minorization on complete step states. This is
not a claim of a one-step full-step minorization or of ergodicity from a
source field; it proves the precise input to the generic IT-shift criterion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryFullStep
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryNoncoboundary

theorem actual_fullStepKernel_two_step_doeblin :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∀ s : SpineStep,
      ENNReal.ofReal ε • stationaryStepLaw≤(fullStepKernel^2) s := by
  obtain ⟨ε,hε,hε1,hminor⟩ := actualSpineKernel_doeblin
  refine ⟨ε,hε,hε1,?_⟩
  intro s
  rw [actual_fullStepKernel_square]
  change ENNReal.ofReal ε • (actualStepKernel ∘ₘ actualStationaryMeasure)≤_
  rw [←Measure.comp_smul]
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA actualStepKernel.aemeasurable,
    Measure.bind_apply hA actualStepKernel.aemeasurable]
  exact lintegral_mono' (hminor (nextAngle s)) le_rfl

end WP.V5.Brownian.BC.StationaryFullStep
