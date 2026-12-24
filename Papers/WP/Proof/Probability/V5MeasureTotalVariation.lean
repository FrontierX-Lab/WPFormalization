import Papers.WP.Proof.Probability.V5BrownianClassicalStatements

/-! Event-supremum TV on underlying measures. No probability or finiteness
proof is stored in this scalar definition. Applications below use genuine
probability measures established by separate theorems. -/
noncomputable section
namespace WP.V5.Brownian.Classical
open MeasureTheory Set

def measureTotalVariationDistance {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) : ℝ :=
  sSup {r : ℝ | ∃ A : Set E,MeasurableSet A ∧ r=|μ.real A-ν.real A|}

lemma measureTotalVariationDistance_probability_eq {E : Type*} [MeasurableSpace E]
    (P Q : ProbabilityMeasure E) :
    measureTotalVariationDistance P.toMeasure Q.toMeasure=totalVariationDistance P Q := rfl

end WP.V5.Brownian.Classical
