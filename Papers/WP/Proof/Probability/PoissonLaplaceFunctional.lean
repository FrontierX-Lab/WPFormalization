import Papers.WP.Proof.Probability.PoissonLaplaceApprox
import Papers.WP.Proof.Probability.PoissonLaplaceSimple

/-! The actual Poisson Laplace functional, derived from finite-window count
laws by simple approximation and dominated convergence. -/
noncomputable section
universe u
namespace WP.Probability
open MeasureTheory Filter Set
open scoped Topology

/-- The Laplace functional under any given Poisson point-process law.
Only local finiteness of the intensity is used; no choice of PPP construction
or uniqueness theorem is needed. -/
theorem poisson_laplace_functional_proved
    (E : Type u) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsLocallyFiniteMeasure ν]
    (QL : ProbabilityMeasure (PointMeasure E)) (hPPP : IsPoissonPointProcessLaw E ν QL)
    (h : E → ℝ) (hh : Measurable h) (hnonneg : ∀ x, 0 ≤ h x)
    (hbound : ∃ C : ℝ, ∀ x, h x ≤ C)
    (hsupport : ∃ K : Set E, IsCompact K ∧ Function.support h ⊆ K) :
    Measurable (fun ξ : PointMeasure E => Real.exp (-(∫ x, h x ∂ξ.toMeasure))) ∧
    (∫ ξ : PointMeasure E, Real.exp (-(∫ x, h x ∂ξ.toMeasure)) ∂QL) =
      Real.exp (-(∫ x, 1 - Real.exp (-h x) ∂ν)) := by
  refine ⟨pointMeasure_laplace_measurable hh, ?_⟩
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨K, hK, hsupport⟩ := hsupport
  have hleft := nonnegativeSimpleApprox_laplace_expectation_tendsto QL h hh hnonneg hC hK hsupport
  have hright := Real.continuous_exp.continuousAt.tendsto.comp
    (nonnegativeSimpleApprox_exp_integral_tendsto ν h hh hnonneg hC hK hsupport).neg
  have heq (n : ℕ) :
      (∫ ξ : PointMeasure E, Real.exp (-(∫ x, nonnegativeSimpleApprox h n x ∂ξ.toMeasure)) ∂QL) =
        Real.exp (-(∫ x, 1 - Real.exp (-nonnegativeSimpleApprox h n x) ∂ν)) :=
    poissonPointProcess_laplace_simpleFunc ν QL hPPP (nonnegativeSimpleApprox h n) K hK
      ((nonnegativeSimpleApprox_support h hh hnonneg n).trans hsupport)
  simp_rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end WP.Probability
