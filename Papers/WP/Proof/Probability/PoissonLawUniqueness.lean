import Papers.WP.Proof.Probability.PointMeasureCountConvergence
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.FinitePoissonPointMeasure

noncomputable section

namespace WP.Probability

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- The actual Poisson point-process law is uniquely determined by its intensity. -/
theorem poissonPointProcessLaw_unique (ν : Measure E) [IsLocallyFiniteMeasure ν]
    (Q₁ Q₂ : ProbabilityMeasure (PointMeasure E))
    (hQ₁ : IsPoissonPointProcessLaw E ν Q₁)
    (hQ₂ : IsPoissonPointProcessLaw E ν Q₂) : Q₁ = Q₂ := by
  let : MetrizableSpace (PointMeasure E) :=
    (pointMeasure_vague_metrizable_secondCountable E).1
  obtain ⟨R, hR⟩ := continuityWindowBasis_exists ν
  have hcounts : ∀ (d : ℕ) (B : Fin d → RelCompactBorelWindow E),
      (∀ i, B i ∈ R) → DisjointWindows E B →
      LawConverges (fun _ : ℕ => (Q₁ : Measure (PointMeasure E)))
        (fun _ ξ => windowCountVector E B ξ)
        (productPoissonMeasure (windowRates E ν B)) id := by
    intro d B _ hd f
    have heq : (∫ ξ, f (windowCountVector E B ξ) ∂(Q₁ : Measure (PointMeasure E))) =
        ∫ z, f z ∂productPoissonMeasure (windowRates E ν B) := by
      simpa only [Function.comp_def] using
        (hQ₁ d B hd).integral_comp f.continuous.measurable.aestronglyMeasurable
    simp only [heq, id_eq]
    exact tendsto_const_nhds
  have hconv : LawConverges (fun _ : ℕ => (Q₁ : Measure (PointMeasure E)))
      (fun _ ξ => ξ) Q₂ id :=
    pointMeasure_lawConverges_of_basis_counts (fun _ => (Q₁ : Measure (PointMeasure E)))
      (fun _ ξ => ξ) (Filter.Eventually.of_forall fun _ => inferInstance)
      (Filter.Eventually.of_forall fun _ => aemeasurable_id) ν R hR Q₂
      (lawConverges_basis_counts_of_disjoint_counts _ _ ν R hR Q₂ hQ₂ hcounts)
  have hlim : Tendsto (fun _ : ℕ => Q₁) atTop (𝓝 Q₂) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Every finite-intensity Poisson law agrees with the actual iid-sample construction. -/
theorem poissonPointProcessLaw_eq_finiteIntensityPoissonLaw (ν : Measure E)
    [IsFiniteMeasure ν] (Q : ProbabilityMeasure (PointMeasure E))
    (hQ : IsPoissonPointProcessLaw E ν Q) : Q = finiteIntensityPoissonLaw ν :=
  poissonPointProcessLaw_unique ν Q _ hQ (finiteIntensityPoissonLaw_isPoisson ν)

end WP.Probability
