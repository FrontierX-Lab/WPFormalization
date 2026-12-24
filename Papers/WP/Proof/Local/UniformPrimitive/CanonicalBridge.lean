import Papers.WP.Proof.Local.UniformPrimitive.UniformBound
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion
import Papers.WP.Proof.Local.Representation.PSLAction

/-! Actual-object and exact-type transport of the frozen proved T0 bound.
The legacy G and its action are the same literal PSL quotient and action.
Ordinary torsion-freeness implies a free PSL action through finite actual
stabilizers; no free SL-preimage claim or extra hypothesis is introduced. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.UniformPrimitiveProof
open WP.V5.Local

/-- The frozen actual displacement window is definitionally the canonical one. -/
theorem primitiveWindow_legacy_eq (Gamma : Subgroup PSL2) (R : ℝ) :
    WP.V5.RootedHolonomy.primitiveWindow Gamma R = primitiveWindow Gamma R := rfl

/-- The ordinary paper torsion condition gives the actual effective PSL free
subgroup action. This uses proper-discontinuity finite stabilizers only. -/
theorem free_psl_of_discrete_torsionFree (Gamma : Subgroup PSL2)
    [DiscreteTopology Gamma] (hTF : TorsionFree Gamma) : IsCancelSMul Gamma ℍ := by
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Gamma
  intro a ha
  obtain ⟨m, hm, hpow⟩ := ha.exists_pow_eq_one
  exact hTF a m hm hpow

/-- Exact canonical complete type, including finiteness and the group-uniform
natural cardinal bound. The bound and scale are fixed BEFORE Gamma varies.
No finite-area restriction or uniform-count assumption is added. -/
theorem uniform_primitive_card_bound :
    ∀ R : ℝ, 0 ≤ R → ∃ M : ℕ, ∀ Gamma : Subgroup PSL2,
      DiscreteTopology Gamma → TorsionFree Gamma →
      (primitiveWindow Gamma R).Finite ∧ (primitiveWindow Gamma R).ncard ≤ M := by
  intro R _
  obtain ⟨M, hM⟩ := WP.V5.Local.UniformPrimitiveProof.uniform_primitiveWindow_bound R
  refine ⟨M, ?_⟩
  intro Gamma hdisc hTF
  let := hdisc
  let := free_psl_of_discrete_torsionFree Gamma hTF
  exact hM Gamma

end WP.V5.Local.UniformPrimitiveProof
