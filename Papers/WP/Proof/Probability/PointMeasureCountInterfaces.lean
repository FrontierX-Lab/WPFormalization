import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.PointMeasureCountReconstruction

noncomputable section

namespace WP.Probability

open MeasureTheory Set
open scoped NNReal

theorem pointMeasure_nnreal_aemeasurable_of_prefix_counts_proved {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure ℝ≥0)
    (hcounts : ∀ b : ℝ≥0,
      AEMeasurable (fun ω => (Ξ ω).count ℝ≥0 (nnrealPrefixWindow b)) μ) :
    AEMeasurable Ξ μ := by
  let := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  exact CountReconstruction.nnreal_aemeasurable_of_prefix_counts μ Ξ hcounts

theorem pointMeasure_aemeasurable_of_basis_counts_proved
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Ξ : Ω → PointMeasure E)
    (ν : Measure E) [IsLocallyFiniteMeasure ν] [Measure.Regular ν]
    (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (hcounts : ∀ B ∈ R, AEMeasurable (fun ω => (Ξ ω).count E B) μ) :
    AEMeasurable Ξ μ := by
  let := (pointMeasure_vague_metrizable_secondCountable E).2
  exact CountReconstruction.pointMeasure_aemeasurable_of_basis_counts μ Ξ ν R hR hcounts


end WP.Probability
