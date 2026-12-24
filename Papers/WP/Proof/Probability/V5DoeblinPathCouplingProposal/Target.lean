import Papers.WP.Proof.Probability.V5SpineClassicalProposal.MarkovTargets

/-! UNINHABITED exact ordinary candidate. No axiom, deferred proof, actual
paper object or desired BC limit is introduced. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.Probability.DoeblinPathCouplingProposal
open SpineClassicalProposal

/-- A consistent WHOLE-path coalescent coupling from finite-step Doeblin.
The marginals are the literal IT laws; intermediate block steps are retained.
T is a genuinely measurable finite Nat-valued time; no stopping-time claim. -/
def FiniteStepPathCouplingTarget : Prop :=
  ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E],
    ∀ ν : Measure E, ∀ K : Kernel E E, [IsProbabilityMeasure ν] → [IsMarkovKernel K] →
      Kernel.Invariant K ν →
      ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ x, ENNReal.ofReal ε • ν ≤ (K^m) x) →
        ∀ μ₀ : Measure E, [IsProbabilityMeasure μ₀] →
          ∃ Q : Measure ((ℕ → E)×(ℕ → E)), IsProbabilityMeasure Q ∧
            Q.map Prod.fst=Kernel.trajMeasure μ₀ (stationaryHistoryKernel K) ∧
            Q.map Prod.snd=Kernel.trajMeasure ν (stationaryHistoryKernel K) ∧
            ∃ T : ((ℕ → E)×(ℕ → E)) → ℕ, Measurable T ∧
              (∀ᵐ ω ∂Q, ∀ n : ℕ, T ω ≤ n → ω.1 n=ω.2 n) ∧
              (∀ n : ℕ, Q.real {ω | m*n < T ω} ≤ (1-ε)^n)

end WP.Probability.DoeblinPathCouplingProposal
