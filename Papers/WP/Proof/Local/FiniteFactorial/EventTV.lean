import Papers.WP.Proof.Local.FiniteFactorial.Expectation
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Factorial
variable {α : Type u} [MeasurableSpace α]

theorem eventRange_bddAbove (mu nu : Measure α) [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    BddAbove (Set.range fun B : {B : Set α // MeasurableSet B} =>
      |(mu B.val).toReal - (nu B.val).toReal|) := by
  refine ⟨(mu univ).toReal + (nu univ).toReal, ?_⟩
  rintro _ ⟨B, rfl⟩
  calc
    |(mu B.val).toReal - (nu B.val).toReal| ≤
        |(mu B.val).toReal| + |(nu B.val).toReal| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (mu B.val).toReal 0 (nu B.val).toReal
    _ = (mu B.val).toReal + (nu B.val).toReal := by simp
    _ ≤ _ := add_le_add
      (ENNReal.toReal_mono (measure_ne_top mu univ) (measure_mono (subset_univ _)))
      (ENNReal.toReal_mono (measure_ne_top nu univ) (measure_mono (subset_univ _)))

theorem event_le_totalVariationDistance (mu nu : Measure α)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (s : Set α) (hs : MeasurableSet s) :
    |(mu s).toReal - (nu s).toReal| ≤ totalVariationDistance mu nu :=
  le_csSup (eventRange_bddAbove mu nu) ⟨⟨s, hs⟩, rfl⟩

theorem totalVariationDistance_nonneg (mu nu : Measure α)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] : 0 ≤ totalVariationDistance mu nu := by
  simpa using event_le_totalVariationDistance mu nu ∅ MeasurableSet.empty

theorem totalVariationDistance_le (mu nu : Measure α) (D : ℝ)
    (hD : ∀ s : Set α, MeasurableSet s → |(mu s).toReal - (nu s).toReal| ≤ D) :
    totalVariationDistance mu nu ≤ D := by
  unfold totalVariationDistance
  refine csSup_le ?_ ?_
  · exact ⟨0, ⟨⟨∅, MeasurableSet.empty⟩, by simp⟩⟩
  · rintro _ ⟨B, rfl⟩
    exact hD B.val B.property

theorem signedVariation_le_two_tv (mu nu : Measure α)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    (mu.toSignedMeasure - nu.toSignedMeasure).variation.real univ ≤
      2 * totalVariationDistance mu nu := by
  let sig : SignedMeasure α := mu.toSignedMeasure - nu.toSignedMeasure
  obtain ⟨s, hs, hp, hn, hpos, hneg⟩ := sig.toJordanDecomposition_spec
  have he : sig.variation.real univ = sig s - sig sᶜ := by
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
      measureReal_add_apply, hpos, hneg,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hp hs MeasurableSet.univ,
      SignedMeasure.toMeasureOfLEZero_real_apply _ hn hs.compl MeasurableSet.univ]
    simp only [inter_univ, sub_eq_add_neg]
  have hp' : sig s ≤ totalVariationDistance mu nu := by
    rw [show sig s = (mu s).toReal - (nu s).toReal from
      Measure.toSignedMeasure_sub_apply hs]
    exact (le_abs_self _).trans (event_le_totalVariationDistance mu nu s hs)
  have hn' : -sig sᶜ ≤ totalVariationDistance mu nu := by
    rw [show sig sᶜ = (mu sᶜ).toReal - (nu sᶜ).toReal from
      Measure.toSignedMeasure_sub_apply hs.compl]
    exact (neg_le_abs _).trans (event_le_totalVariationDistance mu nu sᶜ hs.compl)
  change sig.variation.real univ ≤ _
  rw [he]
  linarith

theorem abs_integral_sub_le_two_mul_tv (mu nu : Measure α)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (f : α → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂mu) - ∫ x, f x ∂nu| ≤
      (2 * C) * totalVariationDistance mu nu := by
  let sig : SignedMeasure α := mu.toSignedMeasure - nu.toSignedMeasure
  let : IsFiniteMeasure sig.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hI (m : Measure α) [IsFiniteMeasure m] : Integrable f m :=
    Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hmu : mu.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hI mu
  have hnu : nu.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hI nu
  have he : (∫ᵛ x, f x ∂<•sig) = (∫ x, f x ∂mu) - ∫ x, f x ∂nu := by
    exact (VectorMeasure.integral_sub_vectorMeasure hmu hnu).trans (by simp)
  have hb := VectorMeasure.norm_integral_le_of_norm_le_const
    (μ := sig) (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hv := signedVariation_le_two_tv mu nu
  rw [he] at hb
  simp only [Real.norm_eq_abs, ContinuousLinearMap.opNorm_flip,
    ContinuousLinearMap.opNorm_lsmul, mul_one] at hb
  calc
    _ ≤ C * sig.variation.real univ := hb
    _ ≤ C * (2 * totalVariationDistance mu nu) := mul_le_mul_of_nonneg_left hv hC
    _ = _ := by ring

end WP.V5.Local.Factorial.TVProof
