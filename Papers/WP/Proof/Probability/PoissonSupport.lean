import Papers.WP.Proof.Probability.PoissonNullWindows
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Mathlib.MeasureTheory.Measure.Comap

/-! Support of Poisson point measures and actual probability measures on
almost-sure measurable subtypes. -/
noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

/-- A PPP charges no Borel set of zero intensity, even if that set is not
relatively compact. -/
theorem poisson_pointMeasure_null_borel
    (E : Type*) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    (A : Set E) (hA : MeasurableSet A) (hν : ν A = 0) :
    ∀ᵐ ξ ∂(Q : Measure (PointMeasure E)), ξ.toMeasure A = 0 := by
  let W : ℕ → RelCompactBorelWindow E := fun n =>
    ⟨A ∩ compactCovering E n,
      hA.inter (isCompact_compactCovering E n).measurableSet,
      (isCompact_compactCovering E n).of_isClosed_subset isClosed_closure
        (closure_minimal inter_subset_right (isCompact_compactCovering E n).isClosed)⟩
  have hW (n : ℕ) : ν (W n).carrier = 0 :=
    measure_mono_null inter_subset_left hν
  have hnull (n : ℕ) := poisson_pointMeasure_null_window E ν Q hQ (W n) (hW n)
  filter_upwards [ae_all_iff.mpr hnull] with ξ hξ
  have hcover : A = ⋃ n, (W n).carrier := by
    dsimp [W]
    rw [← inter_iUnion, iUnion_compactCovering, inter_univ]
  rw [hcover]
  exact measure_iUnion_null hξ

/-- The actual probability measure induced on an almost-sure measurable
subtype. No inhabitant or nonemptiness assumption is added. -/
def probabilityMeasureOnSubtype {α : Type*} [MeasurableSpace α]
    (Q : ProbabilityMeasure α) {S : Set α} (hS : MeasurableSet S)
    (hAE : ∀ᵐ x ∂(Q : Measure α), x ∈ S) : ProbabilityMeasure S :=
  ⟨(Q : Measure α).comap Subtype.val,
    (MeasurableEmbedding.subtype_coe hS).isProbabilityMeasure_comap
      (by simpa only [Subtype.range_coe] using hAE)⟩

/-- The inclusion of the supported subtype has exactly the original law. -/
theorem probabilityMeasureOnSubtype_hasLaw {α : Type*} [MeasurableSpace α]
    (Q : ProbabilityMeasure α) {S : Set α} (hS : MeasurableSet S)
    (hAE : ∀ᵐ x ∂(Q : Measure α), x ∈ S) :
    HasLaw (Subtype.val : S → α) Q (probabilityMeasureOnSubtype Q hS hAE) := by
  constructor
  · exact measurable_subtype_coe.aemeasurable
  · change ((Q : Measure α).comap Subtype.val).map Subtype.val = (Q : Measure α)
    rw [map_comap_subtype_coe hS]
    exact Measure.restrict_eq_self_of_ae_mem hAE

/-- Point measures entirely carried by a Borel set form a measurable subtype
of the genuine vague-Borel point-measure space. -/
lemma measurableSet_pointMeasures_supported {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    {A : Set E} (hA : MeasurableSet A) :
    MeasurableSet {ξ : PointMeasure E | ξ.toMeasure Aᶜ = 0} :=
  measurableSet_eq_fun (pointMeasure_borel_eval_measurable hA.compl) measurable_const

/-- Restricting a PPP law to its actual almost-sure support. The resulting
probability measure lives on supported configurations, with deterministic
support for every element of its sample space. -/
def poissonSupportedProbability {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    {A : Set E} (hA : MeasurableSet A) (hν : ν Aᶜ = 0) :
    ProbabilityMeasure {ξ : PointMeasure E | ξ.toMeasure Aᶜ = 0} :=
  probabilityMeasureOnSubtype Q (measurableSet_pointMeasures_supported hA)
    (poisson_pointMeasure_null_borel E ν Q hQ Aᶜ hA.compl hν)

theorem poissonSupportedProbability_hasLaw {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    {A : Set E} (hA : MeasurableSet A) (hν : ν Aᶜ = 0) :
    HasLaw (Subtype.val : {ξ : PointMeasure E | ξ.toMeasure Aᶜ = 0} → PointMeasure E)
      Q (poissonSupportedProbability ν Q hQ hA hν) :=
  probabilityMeasureOnSubtype_hasLaw Q _ _

/-- Supported configurations retain the exact PPP joint laws on every
finite family of disjoint relatively compact Borel windows. -/
theorem poissonSupportedProbability_windowCounts {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E)) (hQ : IsPoissonPointProcessLaw E ν Q)
    {A : Set E} (hA : MeasurableSet A) (hν : ν Aᶜ = 0)
    {d : ℕ} (B : Fin d → RelCompactBorelWindow E) (hB : DisjointWindows E B) :
    HasLaw (fun ξ : {ξ : PointMeasure E | ξ.toMeasure Aᶜ = 0} => windowCountVector E B ξ.val)
      (productPoissonMeasure (windowRates E ν B)) (poissonSupportedProbability ν Q hQ hA hν) :=
  (hQ d B hB).fun_comp (poissonSupportedProbability_hasLaw ν Q hQ hA hν)

end WP.Probability

