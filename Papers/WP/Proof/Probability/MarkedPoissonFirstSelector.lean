import Papers.WP.Proof.Probability.MarkedFirstSelector
import Papers.WP.Proof.Probability.PoissonNonempty

noncomputable section
namespace WP.Probability
open MeasureTheory Set
open scoped ENNReal NNReal

/-- A genuine measurable finite first-atom selector for every marked Poisson
process in the original infinite-time, positive-finite-mark range. This lemma
does not assert uniqueness or the separate first-arrival distribution. -/
theorem markedPoisson_firstSelector_ae
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν]
    (η : Measure ℕ) [IsFiniteMeasure η]
    (hν : ν univ = ∞) (hη : η univ ≠ 0)
    (Q : ProbabilityMeasure (PointMeasure MarkedLengthSpace))
    (hQ : IsPoissonPointProcessLaw MarkedLengthSpace (ν.prod η) Q) :
    Measurable markedFirstSelector ∧
      ∀ᵐ ξ ∂(Q : Measure (PointMeasure MarkedLengthSpace)),
        MarkedTimePrefixFinite ξ ∧ (markedFirstSelector ξ).1 ≠ ∞ ∧
        IsFirstMarkedPoint ξ (markedFirstSelector ξ) := by
  refine ⟨measurable_markedFirstSelector, ?_⟩
  filter_upwards [markedPoisson_timePrefixFinite_ae ν η Q hQ,
    markedPoisson_nonzero_ae ν η hν hη Q hQ] with ξ hp hn
  exact ⟨hp, markedFirstTime_ne_top_of_prefixFinite ξ hp hn,
    markedFirstSelector_isFirst ξ hp⟩

end WP.Probability
