import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.PrefixTail
import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartTail.PrefixUniqueness

/-! Whole actual Source38 first-tail identification and genuine domination.
All full side trees and both orientations survive; only the first full step
is deleted. No desired law, mixing result or strong-Markov field is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FixedStartTail
open Common SpineKernel StationaryPath FixedStartDomination
open WP.V5.Brownian.TerminalDictionary
open WP.Probability.SpineClassicalProposal

lemma measurable_leftShift_trajectory : Measurable (leftShift : Trajectory → Trajectory) :=
  Measurable.of_eval fun i => measurable_pi_apply (i+1)

def postFirstRawLaw (θ : SpineType) : Measure Trajectory := actualAnglePathKernel ∘ₘ actualSpineKernel θ

lemma postFirstRawLaw_eq_checked (θ : SpineType) : postFirstRawLaw θ=
    checkedTrajectoryLaw (actualStepKernel ∘ₘ actualSpineKernel θ) SourceConstruction.historyKernel := by
  rw [postFirstRawLaw,actualAnglePathKernel,←Measure.comp_assoc,checkedFullPathKernel_comp]

instance postFirstRawLaw_probability (θ : SpineType) : IsProbabilityMeasure (postFirstRawLaw θ) := by
  unfold postFirstRawLaw
  infer_instance

/-- Every actual source with its original exact cylinders has this SAME
whole future law, not just the same terminal angle or finite marginals. -/
theorem actual_source_first_tail (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability.map (fun ω => leftShift ω.val)=postFirstRawLaw θ := by
  apply full_trajectory_eq_of_prefix
  intro h
  have hS : Measurable (fun ω : Spine θ.val => leftShift ω.val) :=
    measurable_leftShift_trajectory.comp measurable_subtype_coe
  calc
    _ = (S.probability.map (fun ω => takePrefix (h+1) ω.val)).map Fin.tail := by
      rw [Measure.map_map (Common.measurable_takePrefix h) hS,
        Measure.map_map (measurable_prefix_tail h) (measurable_spinePrefix θ (h+1))]
      rfl
    _ = (prefixMeasure (h+1) θ.val).map Fin.tail := by rw [S.cylinders]
    _ = ((orderedPrefixKernel (h+1)) θ).map Fin.tail := by rw [orderedPrefixKernel_eq_actual]
    _ = orderedPrefixKernel h ∘ₘ actualSpineKernel θ := actual_prefix_tail h θ
    _ = (postFirstRawLaw θ).map (takePrefix h) := by
      rw [postFirstRawLaw,Measure.map_comp _ _ (Common.measurable_takePrefix h),
        actualAnglePathKernel_prefix]

/-- Domination is now proved on the actual infinite full-trajectory law. It
is NOT used to infer a nonconstant weak limit without further work. -/
theorem actual_post_first_path_dominated : ∃ C : ℝ, 0 < C ∧
    ∀ θ : SpineType, postFirstRawLaw θ ≤
      ENNReal.ofReal (C/H θ.val) • stationaryRawLaw := by
  obtain ⟨C,hC,h⟩ := actualSpineKernel_fixed_start_dominated
  refine ⟨C,hC,?_⟩
  intro θ
  rw [postFirstRawLaw,←actual_stationary_mixture,←Measure.comp_smul]
  exact kernel_comp_mono_measure actualAnglePathKernel (h θ)

theorem actual_post_first_path_absolutelyContinuous (θ : SpineType) :
    postFirstRawLaw θ ≪ stationaryRawLaw := by
  obtain ⟨_C,_hC,h⟩ := actual_post_first_path_dominated
  exact Measure.absolutelyContinuous_of_le_smul (h θ)

theorem actual_source_first_tail_dominated : ∃ C : ℝ, 0 < C ∧
    ∀ (θ : SpineType) (S : ClassicalSpineSource θ),
      S.probability.map (fun ω => leftShift ω.val) ≤
        ENNReal.ofReal (C/H θ.val) • stationaryRawLaw := by
  obtain ⟨C,hC,h⟩ := actual_post_first_path_dominated
  exact ⟨C,hC,fun θ S => (actual_source_first_tail θ S).trans_le (h θ)⟩

end WP.V5.Brownian.BC.FixedStartTail
