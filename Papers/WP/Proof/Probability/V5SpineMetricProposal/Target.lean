import Papers.WP.Proof.Probability.V5SpineClassicalProposal.J1Carrier

/-! TYPE/DATA-ONLY candidate for one missing mature J1 carrier fact.
NO inhabitant, axiom or deferred proof is introduced. The metric is required
to have EXACTLY the already fixed literal clock/matching edistance and the
already fixed original topology; an arbitrary compatible metric cannot fit. -/
noncomputable section
namespace WP.Probability.SpineMetricProposal
open SpineClassicalProposal

def J1LiteralMetricTarget : Prop :=
  ∃ m : MetricSpace Path,
    m.edist=j1EDist ∧
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace=(inferInstance : TopologicalSpace Path)

end WP.Probability.SpineMetricProposal
