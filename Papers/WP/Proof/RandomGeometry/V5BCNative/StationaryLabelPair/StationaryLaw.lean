import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.ParentLIntegral

/-! The exact printed label-pair density is the pushforward of the SAME
actual full-step probability kernel under the SAME stationary angle law.
Probability and the density identity are proved, never data fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure

lemma actual_step_pair_density_lintegral (θ : ℝ) (f : ℝ×ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (labelPair s) ∂spineStepMeasure θ) =
      ∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (2*orientedSplitDensity θ ab.2 ab.1)*f ab := by
  rw [actual_step_pair_lintegral θ f hf,splitAngleMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (split_density_measurable θ)
      (g:=fun ab : ℝ×ℝ => f ab.swap) (hf.comp measurable_swap)]
  simp only [Pi.mul_apply]
  have he : (∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2)*f ab.swap) =
      ∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (orientedSplitDensity θ ab.2 ab.1)*f ab := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_swap (fun ab : ℝ×ℝ =>
      ENNReal.ofReal (orientedSplitDensity θ ab.2 ab.1)*f ab)
  rw [he,←lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)≠∞)]
  apply lintegral_congr
  intro ab
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ)≤2),ENNReal.ofReal_ofNat]
  exact (mul_assoc _ _ _).symm

def stationaryStepLaw : Measure SpineStep := actualStepKernel ∘ₘ actualStationaryMeasure

def stationaryLabelLaw : Measure (ℝ×ℝ) := stationaryStepLaw.map labelPair

lemma stationaryStepLaw_probability : IsProbabilityMeasure stationaryStepLaw := by
  unfold stationaryStepLaw
  infer_instance

lemma stationaryLabelLaw_probability : IsProbabilityMeasure stationaryLabelLaw := by
  let := stationaryStepLaw_probability
  unfold stationaryLabelLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_labelPair.aemeasurable).mpr inferInstance

lemma actual_stationary_label_lintegral (f : ℝ×ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ab, f ab ∂stationaryLabelLaw) =
      ∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (stationaryLabelDensity ab.1 ab.2)*f ab := by
  let g : ℝ → ℝ≥0∞ := fun θ =>
    ∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (2*orientedSplitDensity θ ab.2 ab.1)*f ab
  have hgm : Measurable g :=
    (measurable_oriented_pair_density.mul (hf.comp measurable_snd)).lintegral_prod_right
  rw [stationaryLabelLaw,lintegral_map hf measurable_labelPair,
    stationaryStepLaw,Measure.lintegral_bind (f:=fun s : SpineStep => f (labelPair s)) actualStepKernel.aemeasurable
      (hf.comp measurable_labelPair).aemeasurable]
  simp_rw [actualStepKernel_apply,actual_step_pair_density_lintegral _ f hf]
  change (∫⁻ θ : SpineType, g θ.val ∂actualStationaryMeasure)=_
  have hp : (∫⁻ θ : SpineType, g θ.val ∂actualStationaryMeasure) =
      ∫⁻ θ : ℝ, g θ ∂stationaryTypeMeasure := by
    rw [←actualStationaryMeasure_map,lintegral_map hgm measurable_subtype_coe]
  rw [hp,stationaryTypeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ actual_stationary_density_continuous.measurable.ennreal_ofReal hgm]
  change (∫⁻ θ : ℝ in Ico 0 Real.pi, ENNReal.ofReal (stationaryTypeDensity θ)*
    ∫⁻ ab : ℝ×ℝ, ENNReal.ofReal (2*orientedSplitDensity θ ab.2 ab.1)*f ab)=_
  have hj : Measurable (fun q : ℝ×(ℝ×ℝ) =>
      ENNReal.ofReal (stationaryTypeDensity q.1)*
        (ENNReal.ofReal (2*orientedSplitDensity q.1 q.2.2 q.2.1)*f q.2)) :=
    (actual_stationary_density_continuous.measurable.ennreal_ofReal.comp measurable_fst).mul
      (measurable_oriented_pair_density.mul (hf.comp measurable_snd))
  simp_rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap hj.aemeasurable]
  apply lintegral_congr
  intro ab
  simp_rw [←mul_assoc]
  rw [lintegral_mul_const (f:=fun θ : ℝ => ENNReal.ofReal (stationaryTypeDensity θ)*
      ENNReal.ofReal (2*orientedSplitDensity θ ab.2 ab.1)) (f ab)
      ((actual_stationary_density_continuous.measurable.ennreal_ofReal).mul
      (measurable_oriented_pair_density.comp (measurable_id.prodMk measurable_const))),
    actual_stationary_parent_lintegral]

/-- This is a measure equality for the original full-step pushforward, not a
new arbitrary pair law assumed to have the desired printed density. -/
theorem actual_stationary_label_law : stationaryLabelLaw=
    volume.withDensity (fun ab : ℝ×ℝ => ENNReal.ofReal (stationaryLabelDensity ab.1 ab.2)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [actual_stationary_label_lintegral f hf,
    lintegral_withDensity_eq_lintegral_mul volume measurable_stationaryLabelDensity.ennreal_ofReal hf]
  rfl

end WP.V5.Brownian.BC.StationaryLabelPair
