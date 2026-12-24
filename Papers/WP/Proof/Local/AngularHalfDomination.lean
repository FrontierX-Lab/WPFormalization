import Papers.WP.Proof.Local.AngularStoppedReward
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Marginals
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.SourceTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.PolynomialMoments

/-! The full-step marginals from the half cut are uniformly dominated by the stationary law. -/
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
open StationaryPath StationaryLabelL2 FixedStartTail
open WP.Probability.SpineClassicalProposal

theorem halfHazard_step_le (x : SpineType) :
    ENNReal.ofReal (halfHazard x) • actualStepKernel halfType ≤ actualStepKernel x := by
  unfold halfHazard
  split_ifs with hx
  · rw [actualStepKernel_apply,actualStepKernel_apply]
    have h := spineStepMeasure_restrict_closed_cone x halfType hx
    rw [coneFactor] at h
    rw [← h]
    exact Measure.restrict_le_self
  · simp only [ENNReal.ofReal_zero,zero_smul]
    exact bot_le

theorem halfStep_domination :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ actualStepKernel halfType ≤ c • stationaryStepLaw := by
  let u := ENNReal.ofReal (∫ x, halfHazard x ∂actualStationaryMeasure)
  have hp : 0 < u := by
    have hj : 0 < J0 (firstJ₀Zero/2) := by
      have hh := criticalH_native_pos _ halfType.property
      simpa [H,halfType,show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero/2 by field_simp]
        using hh
    have hc := abs_pos.mpr actual_cos_first_zero_neg.ne
    unfold u
    rw [halfHazard_mean]
    positivity
  refine ⟨u⁻¹,ENNReal.inv_ne_top.mpr hp.ne',?_⟩
  have hu : u = ∫⁻ x, ENNReal.ofReal (halfHazard x) ∂actualStationaryMeasure :=
    ofReal_integral_eq_lintegral_ofReal halfHazard_integrable
      (Eventually.of_forall fun x => (halfHazard_mem x).1)
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.smul_apply,smul_eq_mul,stationaryStepLaw,
    Measure.bind_apply hE actualStepKernel.aemeasurable]
  have hh : u * actualStepKernel halfType E ≤
      ∫⁻ x, actualStepKernel x E ∂actualStationaryMeasure := by
    rw [hu,← lintegral_mul_const _ measurable_halfHazard.ennreal_ofReal]
    apply lintegral_mono
    intro x
    exact (halfHazard_step_le x) E
  have ht := mul_le_mul_right hh u⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hp.ne' ENNReal.ofReal_ne_top,one_mul] at ht
  exact ht

theorem halfSource_first (S : SourceFamily) :
    (sourceKernel S halfType).map (fun ω => ω 0) = actualStepKernel halfType := by
  have hm : Measurable (fun ω : Trajectory => (ω 0,shiftTrajectory ω)) :=
    (measurable_pi_apply 0).prodMk measurable_shiftTrajectory
  have h : (sourceKernel S halfType).map (fun ω => (ω 0,shiftTrajectory ω)) =
      actualStepKernel halfType ⊗ₘ continuationKernel S :=
    source_head_tail_joint S halfType (S halfType)
  have hh := congrArg (Measure.map Prod.fst) h
  rw [Measure.map_map measurable_fst hm] at hh
  exact hh.trans (Measure.fst_compProd _ _)

theorem halfSource_domination (S : SourceFamily) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ i : ℕ,
      (sourceKernel S halfType).map (fun ω => ω i) ≤ c • stationaryStepLaw := by
  obtain ⟨a,ha,h₀⟩ := halfStep_domination
  obtain ⟨C,_,hC⟩ := actual_source_first_tail_dominated
  let b := ENNReal.ofReal (C/H halfType)
  refine ⟨a+b,ENNReal.add_ne_top.mpr ⟨ha,ENNReal.ofReal_ne_top⟩,?_⟩
  intro i
  rw [add_smul]
  cases i with
  | zero =>
    rw [halfSource_first]
    exact h₀.trans (le_add_of_nonneg_right bot_le)
  | succ i =>
    have h := Measure.map_mono (hC halfType (S halfType)) (measurable_pi_apply i)
    have hsh : Measurable (fun ω : Spine halfType.val => leftShift ω.val) :=
      measurable_leftShift_trajectory.comp measurable_subtype_coe
    rw [Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
      actual_stationary_full_step_marginal,
      Measure.map_map (measurable_pi_apply i)
        hsh] at h
    refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ a • stationaryStepLaw from bot_le))
    change ((S halfType).probability.map Subtype.val).map (fun ω => ω (i+1)) ≤ _
    rw [Measure.map_map (measurable_pi_apply (i+1)) measurable_subtype_coe]
    exact h

end WP.V5.Brownian.BC.StationaryLabelPair
