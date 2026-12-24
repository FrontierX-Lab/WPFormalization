import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions
import Papers.WP.Proof.Local.FiniteFactorial.FactorialTV

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
universe u

namespace WP.V5.Local.Factorial

variable {α : Type u} [MeasurableSpace α]

/-- Finite-set factorial kernels are measurable for a standard Borel atom space.
This infrastructure statement is admitted only during Task2 initialization. -/
theorem measurable_orderedFactorialMeasure [StandardBorelSpace α] (j : ℕ) :
    Measurable (fun q : Configuration α => orderedFactorialMeasure q j) :=
  ExpectedProof.measurable_orderedFactorialMeasure j

/-- The exact finite-difference estimate in (W.1), with the true supremum norm. -/
theorem forwardDifference_bound (F : BoundedBorelObservable (α := α))
    (j : ℕ) (a : Fin j → α) :
    |forwardDifference F j a| ≤ (2 : ℝ) ^ j * uniformNorm F :=
  Proof.forwardDifference_bound F j a

/-- The expectation identity in (W.1) for a configuration law with a deterministic
finite atom bound. All factorial measures use ordered tuples and hence the 1/j! factor. -/
theorem factorial_inversion [StandardBorelSpace α]
    (ν : Measure (Configuration α)) [IsProbabilityMeasure ν]
    (M : ℕ) (hM : ∀ᵐ q ∂ν, q.atoms.card ≤ M)
    (F : BoundedBorelObservable (α := α)) :
    (∫ q, F q ∂ν) = F emptyConfiguration +
      ∑ j ∈ Finset.Icc 1 M, (j.factorial : ℝ)⁻¹ *
        ∫ a, forwardDifference F j a ∂expectedFactorialMeasure ν j :=
  ExpectedProof.factorial_inversion ν M hM F

/-- The TV consequence of finite factorial inversion. The bound M is common to
all laws and the limit; this does not claim convergence from unbounded moments. -/
theorem factorial_tv_implies_law_tv [StandardBorelSpace α]
    (ν : ℕ → Measure (Configuration α)) (νlim : Measure (Configuration α))
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure νlim]
    (M : ℕ) (hM : ∀ n, ∀ᵐ q ∂(ν n), q.atoms.card ≤ M)
    (hMlim : ∀ᵐ q ∂νlim, q.atoms.card ≤ M)
    (hα : ∀ j ∈ Finset.Icc 1 M,
      Tendsto (fun n => totalVariationDistance
        (expectedFactorialMeasure (ν n) j) (expectedFactorialMeasure νlim j))
        atTop (𝓝 0)) :
    Tendsto (fun n => totalVariationDistance (ν n) νlim) atTop (𝓝 0) :=
  TVProof.factorial_tv_implies_law_tv ν νlim M hM hMlim hα

end WP.V5.Local.Factorial
