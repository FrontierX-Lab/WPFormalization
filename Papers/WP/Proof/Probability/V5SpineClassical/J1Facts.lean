import Papers.WP.Proof.Probability.V5SpineClassical.J1CompleteMetric

/-! The original J1 topology and Borel facts, with the time-one jump
retained by the coordinate carrier used in the spine process. -/

namespace WP.Probability.SpineClassical
open SpineClassicalProposal

/-- The complete topological and measurable facts for the literal J1 carrier. -/
theorem classical_j1_facts : J1ClassicalFacts :=
  j1ClassicalFacts_iff_completelyMetrizable.mpr classical_j1_completelyMetrizable

end WP.Probability.SpineClassical
