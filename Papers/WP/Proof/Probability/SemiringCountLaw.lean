import Papers.WP.Proof.Probability.SemiringCountRefinement
import Papers.WP.Proof.Probability.FinitePoissonSums

noncomputable section
universe u v

namespace WP.Probability

open Set MeasureTheory Filter
open scoped _root_.Topology

/-- Poisson count laws on disjoint basis windows imply joint count-law
convergence for every finite family from the same semiring, including overlaps. -/
theorem lawConverges_basis_counts_of_disjoint_counts
    {E : Type u} [TopologicalSpace E] [MeasurableSpace E]
    {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Ξ : (n : ℕ) → Ω n → PointMeasure E)
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (hcounts : ∀ (d : ℕ) (B : Fin d → RelCompactBorelWindow E),
      (∀ i, B i ∈ R) → DisjointWindows E B →
      LawConverges μ (fun n ω => windowCountVector E B (Ξ n ω))
        (productPoissonMeasure (windowRates E ν B)) id)
    (d : ℕ) (B : Fin d → RelCompactBorelWindow E) (hB : ∀ i, B i ∈ R) :
    LawConverges μ (fun n ω => windowCountVector E B (Ξ n ω)) Q
      (windowCountVector E B) := by
  classical
  obtain ⟨m, C, A, hCR, hCd, hsum⟩ :=
    CountRefinement.exists_disjoint_count_refinement hR B hB
  let g : (Fin m → ℕ) → Fin d → ℕ := fun z i => ∑ j ∈ A i, z j
  have hg : Continuous g := continuous_of_discreteTopology
  have heq (ξ : PointMeasure E) : g (windowCountVector E C ξ) = windowCountVector E B ξ := by
    funext i
    exact (hsum ξ i).symm
  have hlim := lawConverges_continuous_map μ
    (fun n ω => windowCountVector E C (Ξ n ω))
    (productPoissonMeasure (windowRates E ν C)) id (hcounts m C hCR hCd) g hg
  intro f
  have hint : (∫ z, f (g z) ∂productPoissonMeasure (windowRates E ν C)) =
      ∫ ξ, f (windowCountVector E B ξ) ∂(Q : Measure (PointMeasure E)) := by
    have h := (hQ m C hCd).integral_comp
      (f.continuous.comp hg).measurable.aestronglyMeasurable
    simpa only [Function.comp_def, heq] using h.symm
  simpa only [heq, id_eq, hint] using hlim f

end WP.Probability
