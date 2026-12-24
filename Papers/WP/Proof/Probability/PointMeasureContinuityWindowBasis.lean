import Papers.WP.Proof.Probability.PointMeasureControlMeasure
import Papers.WP.Proof.Probability.ContinuityWindowBasisExists

/-! Continuity windows for an arbitrary law on the actual vague-Borel
space of locally finite point measures. -/
noncomputable section
namespace WP.Probability
open MeasureTheory Set

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- An arbitrary point-process law has an actual countable relatively compact
continuity-window semiring whose boundaries have zero random mass almost surely.
The auxiliary control measure is finite even if every local first moment is infinite. -/
theorem pointMeasure_continuityWindowBasis_exists
    (Q : ProbabilityMeasure (PointMeasure E)) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ Measure.Regular ν ∧
      ∃ R : Set (RelCompactBorelWindow E), ContinuityWindowBasis E ν R ∧
        ∀ B ∈ R, ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
          ξ.toMeasure (frontier B.carrier) = 0 := by
  obtain ⟨ν, hfinite, hregular, hnull⟩ := exists_finitePointMeasureControl Q
  let : IsFiniteMeasure ν := hfinite
  obtain ⟨R, hR⟩ := continuityWindowBasis_exists ν
  refine ⟨ν, hfinite, hregular, R, hR, ?_⟩
  intro B hB
  exact (hnull (frontier B.carrier) isClosed_frontier.measurableSet).mp (hR.continuity B hB)

end WP.Probability

