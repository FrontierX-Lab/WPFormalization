import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Representation
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.FiniteRecipe

/-! TYPE-ONLY finite published recipe candidate. No theorem asserts it.
BC Lemma23 and the finite construction in the proof of Cor22 are the source
candidates; the independent triangle-area mark extension is explicitly a
separate source-scope review question, not silently claimed as verbatim BC.
No infinite limit, RN, Palm or current-paper convergence is a premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteAnySidePriorProposal
open Common VertexRoot FiniteUniformRootMark MeasureTheory Set

/-- Unasserted exact finite common-law proposition on actual objects.
Native N>0; all original leaves are n=N+1. The theta0 is exactly 0.
The author's explicit conditioned forest contains all K children. -/
def PriorFiniteAnySideMarkedRecipe : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ joint : Measure (MarkedCode × FiniteForestSeed), IsProbabilityMeasure joint ∧
      joint.map Prod.fst = markedCodeLaw 0 N ∧
      joint.map Prod.snd = authorConditionedForestLaw (N+1) ∧
      ∀ᵐ p ∂joint, FiniteMarkedForestRepresents p.1 p.2

/-- OWN exact rebase once the independently reviewed author finite joint
law has been supplied. No assertion of the prior proposition is made here. -/
theorem native_finite_anyside_recipe_of_author (h : PriorFiniteAnySideMarkedRecipe)
    (N : ℕ) (hN : 0 < N) :
    ∃ joint : Measure (MarkedCode × FiniteForestSeed), IsProbabilityMeasure joint ∧
      joint.map Prod.fst = markedCodeLaw 0 N ∧
      joint.map Prod.snd = finiteConditionedForestLaw (N+1) ∧
      ∀ᵐ p ∂joint, FiniteMarkedForestRepresents p.1 p.2 := by
  simpa only [actual_author_conditionedForestLaw] using h N hN

end WP.V5.Brownian.BC.FiniteAnySidePriorProposal
