import Papers.WP.Proof.Spectral.RegularizedVariationComponents.VariationSourceExistence
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! Genuine heat-weighted finite signed measures and their Mathlib Jordan
total variation. No sum of an arbitrary difference pair is called Jordan
variation; it is only used as the proved dominating positive measure. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

def weightedMeasure (μ : Measure ℝ≥0) (t : ℝ) : Measure ℝ≥0 :=
  μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-t * (x : ℝ))))

theorem weightedMeasure_finite (μ : Measure ℝ≥0) (t : ℝ)
    (h : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) μ) :
    IsFiniteMeasure (weightedMeasure μ t) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem weightedMeasure_real_univ (μ : Measure ℝ≥0) (t : ℝ)
    (h : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) μ) :
    (weightedMeasure μ t).real univ = ∫ x, Real.exp (-t * (x : ℝ)) ∂μ := by
  rw [Measure.real, weightedMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal h
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), ENNReal.toReal_ofReal]
  exact integral_nonneg fun _x => (Real.exp_pos _).le

def weightedSigned (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    SignedMeasure ℝ≥0 :=
  let _instFinitePositive : IsFiniteMeasure (weightedMeasure p.1.toMeasure t) :=
    weightedMeasure_finite p.1.toMeasure t hp
  let _instFiniteNegative : IsFiniteMeasure (weightedMeasure p.2.toMeasure t) :=
    weightedMeasure_finite p.2.toMeasure t hn
  (weightedMeasure p.1.toMeasure t).toSignedMeasure -
    (weightedMeasure p.2.toMeasure t).toSignedMeasure

theorem weightedSigned_univ (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    weightedSigned p t hp hn univ =
      (∫ x, Real.exp (-t * (x : ℝ)) ∂p.1.toMeasure) -
        ∫ x, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure := by
  let _instPositive : IsFiniteMeasure (weightedMeasure p.1.toMeasure t) :=
    weightedMeasure_finite p.1.toMeasure t hp
  let _instNegative : IsFiniteMeasure (weightedMeasure p.2.toMeasure t) :=
    weightedMeasure_finite p.2.toMeasure t hn
  unfold weightedSigned
  rw [Measure.toSignedMeasure_sub_apply MeasurableSet.univ,
    weightedMeasure_real_univ _ t hp, weightedMeasure_real_univ _ t hn]

theorem weightedSigned_totalVariation_le
    (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (weightedSigned p t hp hn).totalVariation ≤
      weightedMeasure p.1.toMeasure t + weightedMeasure p.2.toMeasure t := by
  let _instPositive : IsFiniteMeasure (weightedMeasure p.1.toMeasure t) :=
    weightedMeasure_finite p.1.toMeasure t hp
  let _instNegative : IsFiniteMeasure (weightedMeasure p.2.toMeasure t) :=
    weightedMeasure_finite p.2.toMeasure t hn
  unfold weightedSigned
  rw [SignedMeasure.totalVariation_eq_variation]
  simpa only [Measure.variation_toSignedMeasure] using
    (VectorMeasure.variation_sub_le (μ := (weightedMeasure p.1.toMeasure t).toSignedMeasure)
      (ν := (weightedMeasure p.2.toMeasure t).toSignedMeasure))

theorem weightedSigned_totalVariation_real_le
    (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (weightedSigned p t hp hn).totalVariation.real univ ≤
      (∫ x, Real.exp (-t * (x : ℝ)) ∂p.1.toMeasure) +
        ∫ x, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure := by
  let _instFinitePositive : IsFiniteMeasure (weightedMeasure p.1.toMeasure t) :=
    weightedMeasure_finite p.1.toMeasure t hp
  let _instFiniteNegative : IsFiniteMeasure (weightedMeasure p.2.toMeasure t) :=
    weightedMeasure_finite p.2.toMeasure t hn
  have hle := weightedSigned_totalVariation_le p t hp hn
  have hb := ENNReal.toReal_mono (measure_ne_top
    (weightedMeasure p.1.toMeasure t + weightedMeasure p.2.toMeasure t) univ) (hle univ)
  change (weightedSigned p t hp hn).totalVariation.real univ ≤
    (weightedMeasure p.1.toMeasure t + weightedMeasure p.2.toMeasure t).real univ at hb
  rw [measureReal_add_apply,
    weightedMeasure_real_univ _ t hp, weightedMeasure_real_univ _ t hn] at hb
  exact hb

theorem totalVariation_real_eq_mass_add_twice_negative (s : SignedMeasure ℝ≥0) :
    s.totalVariation.real univ = s univ + 2 * s.toJordanDecomposition.negPart.real univ := by
  have hv : s.totalVariation.real univ = s.toJordanDecomposition.posPart.real univ +
      s.toJordanDecomposition.negPart.real univ := by
    rw [SignedMeasure.totalVariation, measureReal_add_apply]
  have hm := s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ
  linarith

theorem weightedSigned_negative_real_le
    (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    (weightedSigned p t hp hn).toJordanDecomposition.negPart.real univ ≤
      ∫ x, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure := by
  have hv := weightedSigned_totalVariation_real_le p t hp hn
  rw [totalVariation_real_eq_mass_add_twice_negative, weightedSigned_univ] at hv
  linarith

def weightedCompactTest (t : ℝ) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    CompactlySupportedContinuousMap ℝ≥0 ℝ :=
  ⟨⟨fun x => Real.exp (-t * (x : ℝ)) * F x, by fun_prop⟩, F.hasCompactSupport.mul_left⟩

theorem weightedMeasure_integral (μ : Measure ℝ≥0) (t : ℝ) (F : ℝ≥0 → ℝ) :
    (∫ x, F x ∂weightedMeasure μ t) =
      ∫ x, Real.exp (-t * (x : ℝ)) * F x ∂μ := by
  rw [weightedMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Exact source pairing, rather than an unrelated finite signed measure.
The equality holds for every compact test, with the original heat weight. -/
theorem weightedSigned_pairing
    (p : WP.Probability.RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    (∫ᵛ x, F x ∂<•weightedSigned p t hp hn) =
      WP.Probability.radonDifferencePairing ℝ≥0 p (weightedCompactTest t F) := by
  let _instPositive : IsFiniteMeasure (weightedMeasure p.1.toMeasure t) :=
    weightedMeasure_finite p.1.toMeasure t hp
  let _instNegative : IsFiniteMeasure (weightedMeasure p.2.toMeasure t) :=
    weightedMeasure_finite p.2.toMeasure t hn
  have hFp : ((weightedMeasure p.1.toMeasure t).toSignedMeasure).Integrable (fun x => F x) := by
    change Integrable (fun x => F x) (weightedMeasure p.1.toMeasure t).toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
      F.continuous.integrable_of_hasCompactSupport
        (μ := weightedMeasure p.1.toMeasure t) F.hasCompactSupport
  have hFn : ((weightedMeasure p.2.toMeasure t).toSignedMeasure).Integrable (fun x => F x) := by
    change Integrable (fun x => F x) (weightedMeasure p.2.toMeasure t).toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
      F.continuous.integrable_of_hasCompactSupport
        (μ := weightedMeasure p.2.toMeasure t) F.hasCompactSupport
  unfold weightedSigned
  rw [VectorMeasure.integral_sub_vectorMeasure hFp hFn,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    weightedMeasure_integral,
    weightedMeasure_integral]
  rfl

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
