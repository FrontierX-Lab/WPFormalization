import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.NextMarginal

/-! Actual positive corrected variance for EVERY Borel L2 angle correction.
The whole-step law, next/parent marginals and nonzero property are all proved
on the same objects; no positive-variance or conditional-law field is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryNoncoboundary
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryLabelMean
open StationaryLabelL2 StationaryConditionalMean

lemma actual_corrected_increment_memLp_two (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    MemLp (correctedIncrement g) 2 parentStepLaw := by
  have hd : Integrable (fun p : SpineType×SpineStep => (stepLabelIncrement p.2)^2) parentStepLaw :=
    (Measure.integrable_compProd_snd_iff actual_full_step_increment_square_integrable.aestronglyMeasurable).mpr
      actual_full_step_increment_square_integrable
  have hD : MemLp (fun p : SpineType×SpineStep => stepLabelIncrement p.2) 2 parentStepLaw :=
    (memLp_two_iff_integrable_sq
      (measurable_actual_step_increment.comp measurable_snd).aestronglyMeasurable).mpr hd
  have hN : MemLp (fun p : SpineType×SpineStep => g (nextAngle p.2)) 2 parentStepLaw :=
    (memLp_two_iff_integrable_sq (hg.comp (measurable_nextAngle.comp measurable_snd)).aestronglyMeasurable).mpr
      (actual_next_g_square_integrable g hg hL2)
  have hP : MemLp (fun p : SpineType×SpineStep => g p.1) 2 parentStepLaw :=
    (memLp_two_iff_integrable_sq (hg.comp measurable_fst).aestronglyMeasurable).mpr
      (actual_parent_g_square_integrable g hg hL2)
  exact (hD.add hN).sub hP

lemma actual_corrected_square_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    Integrable (fun p => (correctedIncrement g p)^2) parentStepLaw :=
  (memLp_two_iff_integrable_sq (measurable_correctedIncrement g hg).aestronglyMeasurable).mp
    (actual_corrected_increment_memLp_two g hg hL2)

/-- The paper's strict-variance argument on the SAME actual full-step joint
law. The correcting function may be any Borel L2 representative, so applying
this to a genuine Poisson corrector requires no new conditional-variance field. -/
theorem actual_corrected_second_moment_pos (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    0 < ∫ p, (correctedIncrement g p)^2 ∂parentStepLaw := by
  let := parentStepLaw_probability
  have hi := actual_corrected_square_integrable g hg hL2
  have hn : (∫ p, (correctedIncrement g p)^2 ∂parentStepLaw)≠0 := by
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (correctedIncrement g p)) hi).mp hz
    obtain ⟨p,hp,hpn⟩ := (hae.and (actual_parent_correction_nonzero g hg)).exists
    exact hpn (sq_eq_zero_iff.mp hp)
  exact lt_of_le_of_ne (integral_nonneg (fun p => sq_nonneg (correctedIncrement g p))) (Ne.symm hn)

end WP.V5.Brownian.BC.StationaryNoncoboundary
