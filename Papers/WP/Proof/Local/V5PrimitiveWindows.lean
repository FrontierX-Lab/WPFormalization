import Papers.WP.Proof.Local.PrimitiveWindowDefinitions
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge

/-! Compatibility module for the actual primitive-window definitions and the
proved uniform cardinality bound. -/

namespace WP.V5.Local

/-- First assertion of W.1. The ball-reconstruction assertion is not asserted
here: a common measured PSL₂ quotient-ball representation is still required. -/
theorem uniform_primitive_card_bound :
    ∀ R : ℝ, 0 ≤ R → ∃ M : ℕ, ∀ Γ : Subgroup PSL2,
      DiscreteTopology Γ → TorsionFree Γ →
      (primitiveWindow Γ R).Finite ∧ (primitiveWindow Γ R).ncard ≤ M := by
  exact WP.V5.Local.UniformPrimitiveProof.uniform_primitive_card_bound

end WP.V5.Local
