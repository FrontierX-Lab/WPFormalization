import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.SourceTail

/-! Every original Source38 is the SAME literal full-state IT chain.
All finite side trees and both orientations are retained at every coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.SourceChainDictionary
open Common SpineKernel StationaryLabelPair StationaryFullStep StationaryPath FixedStartTail
open WP.V5.Brownian.TerminalDictionary
open WP.Probability.SpineClassicalProposal

theorem actual_source_raw_law (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability.map Subtype.val=actualAnglePathKernel θ := by
  apply full_trajectory_eq_of_prefix
  intro h
  rw [Measure.map_map (Common.measurable_takePrefix h) measurable_subtype_coe]
  change S.probability.map (fun ω => takePrefix h ω.val)=_
  rw [S.cylinders]
  have hh := congrArg (fun K : Kernel SpineType (PrefixData h) => K θ) (actualAnglePathKernel_prefix h)
  rw [Kernel.map_apply _ (Common.measurable_takePrefix h),orderedPrefixKernel_eq_actual] at hh
  exact hh.symm

theorem actual_source_raw_as_checked (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability.map Subtype.val=
      checkedTrajectoryLaw (actualStepKernel θ) SourceConstruction.historyKernel := by
  rw [actual_source_raw_law,actualAnglePathKernel_apply]

theorem actual_source_full_state_chain (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability.map Subtype.val=
      checkedTrajectoryLaw (actualStepKernel θ) (stationaryHistoryKernel fullStepKernel) := by
  rw [actual_source_raw_as_checked,original_future_eq_stationary_history]

theorem actual_stationary_full_state_chain : stationaryRawLaw=
    checkedTrajectoryLaw stationaryStepLaw (stationaryHistoryKernel fullStepKernel) := by
  rw [stationaryRawLaw,original_future_eq_stationary_history]

end WP.V5.Brownian.BC.SourceChainDictionary
