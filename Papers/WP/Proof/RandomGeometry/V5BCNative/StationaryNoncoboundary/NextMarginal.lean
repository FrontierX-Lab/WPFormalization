import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.RowNonzero

/-! Actual parent and next-angle marginals for the SAME stationary full-step
law. The canonical validAngle retraction is used only outside true support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryNoncoboundary
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryConditionalMean

lemma actual_step_nextAngle_map (θ : SpineType) :
    (actualStepKernel θ).map nextAngle=actualSpineKernel θ := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ico).map_injective
  rw [Measure.map_map measurable_subtype_coe measurable_nextAngle,actualSpineKernel_map]
  have he : (fun s : SpineStep => (nextAngle s).val) =ᵐ[actualStepKernel θ] continuationType := by
    filter_upwards [step_continuation_ae_valid θ] with s hs
    simp only [nextAngle,validAngle_of_valid _ hs]
  calc
    _ = (actualStepKernel θ).map continuationType := Measure.map_congr he
    _ = spineTransitionMeasure θ := step_transition_map θ

lemma actual_nextAngle_kernel : actualStepKernel.map nextAngle=actualSpineKernel := by
  apply Kernel.ext
  intro θ
  rw [Kernel.map_apply _ measurable_nextAngle]
  exact actual_step_nextAngle_map θ

lemma parentStepLaw_fst : parentStepLaw.map Prod.fst=actualStationaryMeasure :=
  Measure.fst_compProd actualStationaryMeasure actualStepKernel

lemma stationary_step_nextAngle_map : stationaryStepLaw.map nextAngle=actualStationaryMeasure := by
  change (actualStepKernel ∘ₘ actualStationaryMeasure).map nextAngle=actualStationaryMeasure
  rw [Measure.map_comp _ _ measurable_nextAngle,actual_nextAngle_kernel]
  exact actualSpineKernel_invariant

lemma parentStepLaw_nextAngle : parentStepLaw.map (fun p => nextAngle p.2)=actualStationaryMeasure := by
  calc
    _ = (parentStepLaw.map Prod.snd).map nextAngle :=
      (Measure.map_map measurable_nextAngle measurable_snd).symm
    _ = _ := by rw [parentStepLaw_snd,stationary_step_nextAngle_map]

lemma actual_parent_g_square_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    Integrable (fun p : SpineType×SpineStep => (g p.1)^2) parentStepLaw := by
  have hi : Integrable (fun θ => (g θ)^2) (parentStepLaw.map Prod.fst) := by
    rw [parentStepLaw_fst]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hL2
  exact (integrable_map_measure (hg.pow_const 2).aestronglyMeasurable measurable_fst.aemeasurable).mp hi

lemma actual_next_g_square_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    Integrable (fun p : SpineType×SpineStep => (g (nextAngle p.2))^2) parentStepLaw := by
  have hi : Integrable (fun θ => (g θ)^2) (parentStepLaw.map (fun p => nextAngle p.2)) := by
    rw [parentStepLaw_nextAngle]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hL2
  exact (integrable_map_measure (hg.pow_const 2).aestronglyMeasurable
    (measurable_nextAngle.comp measurable_snd).aemeasurable).mp hi

end WP.V5.Brownian.BC.StationaryNoncoboundary
