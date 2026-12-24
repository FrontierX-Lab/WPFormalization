import Papers.WP.Proof.Probability.V5SignedRadonVague

noncomputable section
set_option autoImplicit false
universe u
namespace WP.Probability.LocallyFiniteSignedRadonMeasure
open scoped Topology CompactlySupported

/-- Extensionality is literal equality in the defining C_c-pairing quotient.
No conventional signed-measure representation or Riesz theorem is invoked. -/
theorem pairing_ext {E:Type u} [TopologicalSpace E] [MeasurableSpace E]
    (m n:WP.Probability.LocallyFiniteSignedRadonMeasure E)
    (h:∀F:CompactlySupportedContinuousMap E ℝ,pairing E m F=pairing E n F) : m=n := by
  revert h
  refine Quotient.inductionOn₂ m n ?_
  intro p q h
  exact Quotient.sound h

end WP.Probability.LocallyFiniteSignedRadonMeasure
