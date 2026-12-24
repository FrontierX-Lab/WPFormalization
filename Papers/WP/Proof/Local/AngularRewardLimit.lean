import Papers.WP.Proof.Local.AngularLogContraction
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialVariance

/-! Pass from the regularized first-block sum to the original signed label. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut
open OrdinaryOffspring

theorem stoppedReward_pointwise (w : Spine halfType.val) :
    Tendsto (fun e => stoppedReward e w.val) (𝓝[>] 0)
      (𝓝 (-actualBlackMutantPhysicalLabelIncrement (cutRoot w.val) / 2)) := by
  have h := tendsto_finsetSum (f := fun i e => angularStep e (w.val i))
    (a := fun i => -stepLabelIncrement (w.val i) / 2) (Finset.range (cutLength w.val))
    (fun i _ => angularStep_limit (w.property i))
  have hl : actualBlackMutantPhysicalLabelIncrement (cutRoot w.val) =
      ∑ i ∈ Finset.range (cutLength w.val), stepLabelIncrement (w.val i) :=
    (originalBlackKestenStep_physical_length_and_label w.val).2
  rw [hl,← Finset.sum_neg_distrib,Finset.sum_div]
  exact h

theorem stoppedReward_domination (w : Spine halfType.val) {e : ℝ} (he : 0 < e) :
    ‖stoppedReward e w.val ^ 2‖ ≤ blockEnvelope w.val := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact finite_reward_dominated (cutLength w.val) (fun i => angularStep e (w.val i))
    (fun i => stepLabelIncrement (w.val i)) (fun i => angularStep_bound he (w.property i))

theorem actual_label_sq_integral (S : SourceFamily) :
    (∫ ω, actualBlackMutantPhysicalLabelIncrement (cutRoot ω) ^ 2 ∂sourceKernel S halfType) =
      actualBlackKestenLabelSecondMoment.toReal := by
  have hm := measurable_actualBlackMutantPhysicalLabelIncrement.pow_const (2 : ℕ)
  rw [← integral_map measurable_cutRoot.aemeasurable hm.aestronglyMeasurable,cutRoot_law,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hm.aestronglyMeasurable]
  rfl

theorem stoppedReward_second_limit (S : SourceFamily) :
    Tendsto (fun e => ∫ ω, stoppedReward e ω ^ 2 ∂sourceKernel S halfType)
      (𝓝[>] 0) (𝓝 (actualBlackKestenLabelSecondMoment.toReal / 4)) := by
  let T := S halfType
  have hi : Integrable (fun w => blockEnvelope w.val) T.probability :=
    (integrable_map_measure (blockEnvelope_integrable S).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp (blockEnvelope_integrable S)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := T.probability) (l := 𝓝[>] (0 : ℝ))
    (F := fun e w => stoppedReward e w.val ^ 2)
    (f := fun w => (-actualBlackMutantPhysicalLabelIncrement (cutRoot w.val) / 2)^2)
    (fun w => blockEnvelope w.val)
    (eventually_mem_nhdsWithin.mono fun e he =>
      (((measurable_stoppedReward he).comp measurable_subtype_coe).pow_const
        2).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun e he =>
      Eventually.of_forall fun w => stoppedReward_domination w he)
    hi (Eventually.of_forall fun w => (stoppedReward_pointwise w).pow 2)
  have ht : (∫ w, (-actualBlackMutantPhysicalLabelIncrement (cutRoot w.val) / 2)^2
      ∂T.probability) = actualBlackKestenLabelSecondMoment.toReal / 4 := by
    have hm := (measurable_actualBlackMutantPhysicalLabelIncrement.comp
      measurable_cutRoot).pow_const (2 : ℕ)
    have hp : (∫ w, actualBlackMutantPhysicalLabelIncrement (cutRoot w.val) ^ 2
        ∂T.probability) = actualBlackKestenLabelSecondMoment.toReal :=
      (integral_map measurable_subtype_coe.aemeasurable hm.aestronglyMeasurable).symm.trans
        (actual_label_sq_integral S)
    simp only [div_pow,neg_sq,integral_div,hp]
    norm_num
  rw [ht] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (integral_map measurable_subtype_coe.aemeasurable
    ((measurable_stoppedReward he).pow_const 2).aestronglyMeasurable).symm

end WP.V5.Brownian.BC.StationaryLabelPair
