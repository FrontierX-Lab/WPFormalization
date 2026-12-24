import Papers.WP.Proof.Local.AngularRowMeasure

/-! Bochner integration of the peak and continuing angles for each initial angle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


theorem actual_peakPair_integral (x : SpineType) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun s => f (peakPair s)) (spineStepMeasure x)) :
    (∫ s, f (peakPair s) ∂spineStepMeasure x) =
      ∫ t in (x : ℝ)..Real.pi, ∫ y in 0..t, (2 * (Fcrit (t-y) * H y / H x)) * f (t,y) := by
  have hd : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), peakDensity x p < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hw := (integrable_map_measure hf.aestronglyMeasurable
    measurable_peakPair.aemeasurable).mpr hi
  rw [actual_peakPair_map, integrable_withDensity_iff (measurable_peakDensity x) hd] at hw
  let g : ℝ × ℝ → ℝ := fun p => (peakDensity x p).toReal * f p
  have hg : Integrable g ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [g,mul_comm] using hw
  rw [← integral_map measurable_peakPair.aemeasurable hf.aestronglyMeasurable,
    actual_peakPair_map, integral_withDensity_eq_integral_toReal_smul
      (measurable_peakDensity x) hd, Measure.volume_eq_prod]
  change (∫ p, g p ∂(volume.prod volume)) = _
  rw [integral_prod _ hg, intervalIntegral.integral_of_le x.property.2.le,
    ← restrict_Ioo_eq_restrict_Ioc, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioo (x : ℝ) Real.pi
  · have ht' : 0 ≤ t := x.property.1.trans ht.1.le
    rw [indicator_of_mem ht, intervalIntegral.integral_of_le ht',
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with y
    simp only [g,peakDensity_real,ht,true_and,indicator,ite_mul,zero_mul]
  · rw [indicator_of_notMem ht]
    simp only [g,peakDensity_real,ht,false_and,↓reduceIte,zero_mul,integral_zero]

end WP.V5.Brownian.BC.StationaryLabelPair
