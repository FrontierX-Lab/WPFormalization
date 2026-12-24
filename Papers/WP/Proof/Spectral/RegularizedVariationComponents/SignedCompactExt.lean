import Papers.WP.Proof.Spectral.RegularizedVariationComponents.WeightedSigned
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Finite signed C_c extensionality from Mathlib's proved positive Radon
extensionality. This makes the heat-weighted signed source intrinsic to
the original compact functional, not to its chosen difference pair. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan

theorem signed_integral_Jordan (s : SignedMeasure ℝ≥0)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) :
    (∫ᵛ x, F x ∂<•s) = (∫ x, F x ∂s.toJordanDecomposition.posPart) -
      ∫ x, F x ∂s.toJordanDecomposition.negPart := by
  have hInt (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
      μ.toSignedMeasure.Integrable (fun x => F x) := by
    change Integrable (fun x => F x) μ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
      F.continuous.integrable_of_hasCompactSupport (μ := μ) F.hasCompactSupport
  have h := congrArg (fun u : SignedMeasure ℝ≥0 => ∫ᵛ x, F x ∂<•u)
    s.toSignedMeasure_toJordanDecomposition
  change (∫ᵛ x, F x ∂<•(s.toJordanDecomposition.posPart.toSignedMeasure -
    s.toJordanDecomposition.negPart.toSignedMeasure)) = _ at h
  rw [VectorMeasure.integral_sub_vectorMeasure (hInt _) (hInt _),
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure] at h
  exact h.symm

theorem signedMeasure_ext_compact (s u : SignedMeasure ℝ≥0)
    (h : ∀ F : CompactlySupportedContinuousMap ℝ≥0 ℝ,
      (∫ᵛ x, F x ∂<•s) = ∫ᵛ x, F x ∂<•u) : s = u := by
  have hsum : s.toJordanDecomposition.posPart + u.toJordanDecomposition.negPart =
      u.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    have hInt (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Integrable (fun x => F x) μ := by
      simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
        F.continuous.integrable_of_hasCompactSupport (μ := μ) F.hasCompactSupport
    have he := h F
    rw [signed_integral_Jordan, signed_integral_Jordan] at he
    rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _)]
    linarith
  ext A hA
  have he := congrArg (fun μ : Measure ℝ≥0 => μ.real A) hsum
  rw [measureReal_add_apply, measureReal_add_apply] at he
  have hs := s.apply_eq_posPart_real_sub_negPart_real hA
  have hu := u.apply_eq_posPart_real_sub_negPart_real hA
  linarith

theorem existsUnique_weighted_source_of_pair
    (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
    (hpm : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p = m)
    (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure) :
    ∃! s : SignedMeasure ℝ≥0,
      ∀ F : CompactlySupportedContinuousMap ℝ≥0 ℝ,
        (∫ᵛ x, F x ∂<•s) = WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
          m (weightedCompactTest t F) := by
  refine ⟨weightedSigned p t hp hn, ?_, ?_⟩
  · intro F
    rw [← hpm]
    exact weightedSigned_pairing p t hp hn F
  · intro u hu
    apply signedMeasure_ext_compact
    intro F
    exact (hu F).trans (by rw [← hpm]; exact (weightedSigned_pairing p t hp hn F).symm)

theorem weightedSigned_eq_of_same_source
    (p q : WP.Probability.RadonDifferencePair ℝ≥0)
    (heq : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q)
    (t : ℝ)
    (hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure)
    (hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure)
    (hqp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) q.1.toMeasure)
    (hqn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) q.2.toMeasure) :
    weightedSigned p t hp hn = weightedSigned q t hqp hqn := by
  apply signedMeasure_ext_compact
  intro F
  rw [weightedSigned_pairing, weightedSigned_pairing]
  change WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p) _ =
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q) _
  rw [heq]

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
