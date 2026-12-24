import Papers.WP.Proof.Probability.GenericPointMeasureCoordinates
import Math.Probability.FiniteMeasureTopology
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section

namespace WP.Probability

open MeasureTheory TopologicalSpace
open scoped _root_.Topology NNReal

theorem pointMeasure_vague_metrizable_secondCountable
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] :
    MetrizableSpace (PointMeasure E) ∧ SecondCountableTopology (PointMeasure E) := by
  let : MetrizableSpace (FiniteMeasure E) := finiteMeasure_metrizable
  let (n : ℕ) : SecondCountableTopology (GenericVagueCoordinate E n) :=
    supportedFiniteMeasure_secondCountable (genericVagueCutoff E n).hasCompactSupport
  exact ⟨(genericCompactVagueCoordinates_isEmbedding E).metrizableSpace,
    (genericCompactVagueCoordinates_isInducing E).secondCountableTopology⟩

example : MetrizableSpace (PointMeasure ℝ≥0) ∧ SecondCountableTopology (PointMeasure ℝ≥0) :=
  pointMeasure_vague_metrizable_secondCountable ℝ≥0


end WP.Probability
