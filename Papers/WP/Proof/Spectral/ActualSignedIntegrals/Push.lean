import Papers.WP.Proof.Spectral.ActualSignedRadon.Pair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! OWN exact pushforward/withDensity integral conversion. This small
computation applies to actual C_c tests and the subsequent complex heat tests. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma densityEnergy_integral (f : ℝ→ℝ) (hf : Continuous f) (hf0 : ∀r,0≤f r)
    (F : ℝ→V) (hF : Continuous F) :
    (∫x,F x ∂(densityEnergyRadon f hf).toMeasure)=
      ∫r,f r • F (spectralEnergy r) := by
  rw [densityEnergyRadon_measure,integral_map spectralEnergy_continuous.measurable.aemeasurable
    hF.stronglyMeasurable.aestronglyMeasurable]
  change (∫r,F (spectralEnergy r) ∂volume.withDensity
    (fun r=>(Real.toNNReal (f r):ℝ≥0∞)))=_
  rw [integral_withDensity_eq_integral_smul (f:=fun r=>Real.toNNReal (f r)) (continuous_real_toNNReal.comp hf).measurable]
  apply integral_congr_ae
  filter_upwards [] with r
  simp only [NNReal.smul_def,Real.coe_toNNReal _ (hf0 r)]

lemma densityEnergy_integrable_iff (f : ℝ→ℝ) (hf : Continuous f) (hf0 : ∀r,0≤f r)
    (F : ℝ→V) (hF : Continuous F) :
    Integrable F (densityEnergyRadon f hf).toMeasure ↔
      Integrable (fun r=>f r • F (spectralEnergy r)) := by
  rw [densityEnergyRadon_measure,integrable_map_measure hF.stronglyMeasurable.aestronglyMeasurable
    spectralEnergy_continuous.measurable.aemeasurable]
  change Integrable (F ∘ spectralEnergy)
    (volume.withDensity (fun r=>(Real.toNNReal (f r):ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul (f:=fun r=>Real.toNNReal (f r)) (continuous_real_toNNReal.comp hf).measurable]
  have he : (fun r=>(Real.toNNReal (f r)) • (F ∘ spectralEnergy) r)=
      (fun r=>f r • F (spectralEnergy r)) := by
    funext r
    simp only [Function.comp_def,NNReal.smul_def,Real.coe_toNNReal _ (hf0 r)]
  rw [he]

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
