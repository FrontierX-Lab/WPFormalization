import Papers.WP.Proof.Probability.CountTopology
import Papers.WP.Proof.Probability.FiniteCoordinateLaw
import Papers.WP.Proof.Probability.SemiringCountLaw
import Papers.WP.Proof.Probability.FactorialMomentsPositive
import Papers.WP.Proof.Probability.PointMeasureContinuityWindowBasis

/-! Weak convergence criteria in the original compact-test vague topology.
The auxiliary count topology appears only inside the proofs. -/
noncomputable section
universe u v

namespace WP.Probability

open Set MeasureTheory Filter
open scoped _root_.Topology

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

/-- Joint laws of every finite family in a countable local window basis
already determine weak convergence in the genuine vague topology. -/
theorem pointMeasure_lawConverges_of_basis_counts {Ω : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    (Ξ : (n : ℕ) → Ω n → PointMeasure E)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hΞ : ∀ᶠ n in atTop, AEMeasurable (Ξ n) (μ n))
    (ν : Measure E) (R : Set (RelCompactBorelWindow E))
    (hR : ContinuityWindowBasis E ν R) (Q : ProbabilityMeasure (PointMeasure E))
    (hcounts : ∀ (d : ℕ) (B : Fin d → RelCompactBorelWindow E),
      (∀ i, B i ∈ R) →
      LawConverges μ (fun n ω => windowCountVector E B (Ξ n ω)) Q (windowCountVector E B)) :
    LawConverges μ Ξ Q id := by
  let : Countable R := hR.countable.to_subtype
  let Xc : (n : ℕ) → Ω n → PointMeasureCountSpace E R :=
    fun n ω => countSpaceOfVague E R (Ξ n ω)
  let Qc : ProbabilityMeasure (PointMeasureCountSpace E R) := Q.map (countSpaceOfVague E R)
  have hm := measurable_countSpaceOfVague E R
  have hXc : ∀ᶠ n in atTop, AEMeasurable (Xc n) (μ n) :=
    hΞ.mono (fun n hn => hm.comp_aemeasurable hn)
  have hcoord : ∀ (d : ℕ) (b : Fin d → R),
      LawConverges μ (fun n ω i => countSpaceCoordinates E R (Xc n ω) (b i)) Qc
        (fun ξ i => countSpaceCoordinates E R ξ (b i)) := by
    intro d b f
    have hf : Measurable (fun ξ : PointMeasureCountSpace E R =>
        f (fun i => countSpaceCoordinates E R ξ (b i))) :=
      f.continuous.measurable.comp
        (continuous_pi (fun i => (continuous_apply (b i)).comp
          (continuous_countSpaceCoordinates E R))).measurable
    have heq : (∫ ξ, f (fun i => countSpaceCoordinates E R ξ (b i)) ∂(Qc : Measure _)) =
        ∫ ξ, f (windowCountVector E (fun i => (b i).val) ξ) ∂(Q : Measure _) :=
      integral_map hm.aemeasurable hf.aestronglyMeasurable
    rw [heq]
    exact hcounts d (fun i => (b i).val) (fun i => (b i).property) f
  have haux := lawConverges_of_eventually_finite_coordinates
    (countSpaceCoordinates_isInducing E R) μ Xc hprob hXc Qc hcoord
  have hmap := lawConverges_continuous_map μ Xc Qc id haux
    (countSpaceToVague E R) (continuous_countSpaceToVague E hR)
  intro f
  have heq : (∫ ξ, f (countSpaceToVague E R ξ) ∂(Qc : Measure _)) =
      ∫ ξ, f ξ ∂(Q : Measure _) :=
    integral_map hm.aemeasurable
      (f.continuous.comp (continuous_countSpaceToVague E hR)).measurable.aestronglyMeasurable
  simpa only [id_eq, Xc, countSpaceToVague_ofVague, heq] using hmap f

/-- Exact count-vector criterion, with all original varying-source and eventual
hypotheses and no moment assumptions on the target point-process law. -/
theorem pointMeasure_vague_of_count_vectors_proved (E : Type u)
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Ξ : (n : ℕ) → Ω n → PointMeasure E)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hΞ : ∀ᶠ n in atTop, AEMeasurable (Ξ n) (μ n))
    (Q : ProbabilityMeasure (PointMeasure E))
    (hcounts : ∀ d : ℕ, ∀ B : Fin d → RelCompactBorelWindow E,
      (∀ i, ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
        ξ.toMeasure (frontier (B i).carrier) = 0) →
      LawConverges μ (fun n ω => windowCountVector E B (Ξ n ω)) Q (windowCountVector E B)) :
    LawConverges μ Ξ Q (fun ξ => ξ) := by
  obtain ⟨ν, _, _, R, hR, hnull⟩ := pointMeasure_continuityWindowBasis_exists Q
  exact pointMeasure_lawConverges_of_basis_counts μ Ξ hprob hΞ ν R hR Q
    (fun d B hB => hcounts d B (fun i => hnull (B i) (hB i)))

/-- Exact disjoint semiring count-law criterion. -/
theorem pointMeasure_vague_of_semiring_count_laws_proved (E : Type u)
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Ξ : (n : ℕ) → Ω n → PointMeasure E)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hΞ : ∀ᶠ n in atTop, AEMeasurable (Ξ n) (μ n))
    (ν : Measure E) [IsLocallyFiniteMeasure ν] [Measure.Regular ν]
    (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (hcounts : ∀ d : ℕ, ∀ B : Fin d → RelCompactBorelWindow E,
      (∀ i, B i ∈ R) → DisjointWindows E B →
      LawConverges μ (fun n ω => windowCountVector E B (Ξ n ω))
        (productPoissonMeasure (windowRates E ν B)) (fun z => z)) :
    LawConverges μ Ξ Q (fun ξ => ξ) := by
  exact pointMeasure_lawConverges_of_basis_counts μ Ξ hprob hΞ ν R hR Q
    (lawConverges_basis_counts_of_disjoint_counts μ Ξ ν R hR Q hQ hcounts)

/-- Exact semiring mixed-factorial criterion, including empty vectors and zero rates. -/
theorem pointMeasure_vague_of_semiring_mixed_factorials_proved (E : Type u)
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {Ω : ℕ → Type v} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (Ξ : (n : ℕ) → Ω n → PointMeasure E)
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hΞ : ∀ᶠ n in atTop, AEMeasurable (Ξ n) (μ n))
    (ν : Measure E) [IsLocallyFiniteMeasure ν] [Measure.Regular ν]
    (R : Set (RelCompactBorelWindow E)) (hR : ContinuityWindowBasis E ν R)
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (hmom : ∀ d : ℕ, ∀ B : Fin d → RelCompactBorelWindow E,
      (∀ i, B i ∈ R) → DisjointWindows E B →
      MixedFactorialMomentLimit μ (fun n ω => windowCountVector E B (Ξ n ω)) (windowRates E ν B)) :
    LawConverges μ Ξ Q (fun ξ => ξ) := by
  apply pointMeasure_vague_of_semiring_count_laws_proved E μ Ξ hprob hΞ ν R hR Q hQ
  intro d B hB hd
  apply factorial_moments_poisson_from_mixed_moments μ _ hprob _ _ (hmom d B hB hd)
  filter_upwards [hΞ] with n hn
  exact (Measurable.of_eval (fun i => pointMeasure_vague_count_measurable (B i))).comp_aemeasurable hn

end WP.Probability
