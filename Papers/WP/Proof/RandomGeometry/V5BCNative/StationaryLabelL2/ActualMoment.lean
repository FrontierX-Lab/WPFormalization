import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.SinSquare
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual source L2 hypothesis on the SAME pair and original FULL-step laws.
No finite-moment or desired central-limit law is a model field or premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryLabelL2
open Common StationaryLabelPair StationaryLabelMean

lemma actual_log_sin_first_square_integrable :
    Integrable (fun ab : ℝ×ℝ => (Real.log (Real.sin ab.1))^2) stationaryLabelLaw := by
  have hi : IntegrableOn (fun a : ℝ => (Real.log (Real.sin a))^2) (Icc 0 Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le).mp log_sin_square_intervalIntegrable
  have hp : Integrable (fun ab : ℝ×ℝ => (Real.log (Real.sin ab.1))^2) (volume.restrict pairBox) := by
    rw [pairBox,Measure.volume_eq_prod,←Measure.prod_restrict]
    exact hi.comp_fst _
  obtain ⟨D,_hD,hdom⟩ := actual_pair_box_domination
  exact (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom

lemma actual_pair_increment_square_integrable :
    Integrable (fun ab : ℝ×ℝ => (leftLabelIncrement ab.1 ab.2)^2) stationaryLabelLaw := by
  have hc := actual_pair_reflection.integrable_comp_of_integrable actual_log_sin_first_square_integrable
  have hd := (actual_log_sin_first_square_integrable.add hc).const_mul 8
  refine hd.mono' (measurable_pair_increment.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [actual_increment_log_difference_ae] with ab hab
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hab]
  dsimp only [Function.comp_apply,Pi.add_apply]
  nlinarith [sq_nonneg (Real.log (Real.sin ab.1)+Real.log (Real.sin (reflectPair ab).1))]

theorem actual_pair_increment_memLp_two :
    MemLp (fun ab : ℝ×ℝ => leftLabelIncrement ab.1 ab.2) 2 stationaryLabelLaw :=
  (memLp_two_iff_integrable_sq measurable_pair_increment.aestronglyMeasurable).mpr
    actual_pair_increment_square_integrable

lemma measurable_actual_step_increment : Measurable stepLabelIncrement := by
  have hm := measurable_pair_increment.comp measurable_labelPair
  rw [show stepLabelIncrement=(fun s => leftLabelIncrement (labelPair s).1 (labelPair s).2)
    from funext actual_step_increment_pair]
  exact hm

theorem actual_full_step_increment_square_integrable :
    Integrable (fun s => (stepLabelIncrement s)^2) stationaryStepLaw := by
  have hp : Integrable (fun s : SpineStep => (leftLabelIncrement (labelPair s).1 (labelPair s).2)^2)
      stationaryStepLaw :=
    (integrable_map_measure (measurable_pair_increment.pow_const 2).aestronglyMeasurable
      measurable_labelPair.aemeasurable).mp actual_pair_increment_square_integrable
  exact hp.congr (Filter.Eventually.of_forall (fun s => by
    change (leftLabelIncrement (labelPair s).1 (labelPair s).2)^2=(stepLabelIncrement s)^2
    rw [actual_step_increment_pair]))

/-- The actual finite, centered L2 label increment needed by the paper's
Poisson-corrector proof. No positive variance, martingale or FCLT is claimed. -/
theorem actual_full_step_centered_L2 :
    MemLp stepLabelIncrement 2 stationaryStepLaw ∧
      (∫ s, stepLabelIncrement s ∂stationaryStepLaw)=0 := by
  exact ⟨(memLp_two_iff_integrable_sq measurable_actual_step_increment.aestronglyMeasurable).mpr
    actual_full_step_increment_square_integrable,actual_full_step_increment_centered.2⟩

end WP.V5.Brownian.BC.StationaryLabelL2
