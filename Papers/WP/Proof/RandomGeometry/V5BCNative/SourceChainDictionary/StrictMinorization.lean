import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceChainDictionary.WholeLaw

/-! The already proved actual TWO-step full-state Doeblin input, made strict
without changing its full-state invariant measure or any endpoint convention. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.SourceChainDictionary
open Common StationaryLabelPair StationaryFullStep

theorem actual_strict_full_state_two_step_doeblin : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ s : SpineStep, ENNReal.ofReal ε • stationaryStepLaw ≤ (fullStepKernel^2) s := by
  obtain ⟨ε,hε,hε1,hminor⟩ := actual_fullStepKernel_two_step_doeblin
  refine ⟨ε/2,by positivity,by linarith,?_⟩
  intro s
  apply le_trans ?_ (hminor s)
  apply Measure.le_iff.mpr
  intro A _hA
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith : ε/2 ≤ ε)) zero_le

end WP.V5.Brownian.BC.SourceChainDictionary
