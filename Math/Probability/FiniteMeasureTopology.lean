import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Metrizability of finite measures and countability on a fixed compact support

The normalization of `μ + δ_a`, together with its mass, embeds finite measures
into a product containing probability measures. Adding the fixed atom avoids a
normalization discontinuity at zero. Fixed compact support is sigma compact by
the compact bounded-mass sets in Prokhorov's theorem.
-/

noncomputable section
namespace WP.Probability

open MeasureTheory Filter Set TopologicalSpace
open scoped NNReal _root_.Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Translation by a fixed finite measure preserves and reflects weak convergence. -/
theorem finiteMeasure_tendsto_add_iff {ι : Type*} {L : Filter ι}
    {μs : ι → FiniteMeasure E} {μ : FiniteMeasure E} (ν : FiniteMeasure E) :
    Tendsto (fun i => μs i + ν) L (𝓝 (μ + ν)) ↔ Tendsto μs L (𝓝 μ) := by
  constructor
  · intro h
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hf := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h f).sub_const
      (∫ x, f x ∂(ν : Measure E))
    simpa only [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _),
      add_sub_cancel_right] using hf
  · intro h
    exact h.add tendsto_const_nhds

/-- A fixed actual unit atom, viewed as a finite measure. -/
def finiteMeasureAnchor (a : E) : FiniteMeasure E := ⟨Measure.dirac a, inferInstance⟩

omit [TopologicalSpace E] [BorelSpace E] in
@[simp] theorem finiteMeasureAnchor_mass (a : E) : (finiteMeasureAnchor a).mass = 1 := by
  simp [finiteMeasureAnchor, FiniteMeasure.mass]

omit [TopologicalSpace E] [BorelSpace E] in
/-- Adding the anchor makes normalization well-defined away from zero at every input. -/
theorem finiteMeasure_add_anchor_ne_zero (a : E) (μ : FiniteMeasure E) :
    μ + finiteMeasureAnchor a ≠ 0 := by
  intro h
  have hm := congrArg FiniteMeasure.mass h
  have hmass : (μ + finiteMeasureAnchor a).mass = μ.mass + 1 := by
    change (μ + finiteMeasureAnchor a) Set.univ = μ Set.univ + 1
    rw [FiniteMeasure.coeFn_add]
    simp [finiteMeasureAnchor]
  rw [hmass, FiniteMeasure.zero_mass] at hm
  exact (by positivity : (0 : ℝ≥0) < μ.mass + 1).ne' hm

section Nonempty
variable [Nonempty E]

/-- Mass and normalized anchored law of an actual finite measure. -/
def finiteMeasureCoordinates (a : E) (μ : FiniteMeasure E) :
    ℝ≥0 × ProbabilityMeasure E :=
  ((μ + finiteMeasureAnchor a).mass, (μ + finiteMeasureAnchor a).normalize)

theorem continuous_finiteMeasureCoordinates (a : E) :
    Continuous (finiteMeasureCoordinates a) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  apply ContinuousAt.prodMk
  · exact FiniteMeasure.continuous_mass.continuousAt.comp
      (continuous_id.add continuous_const).continuousAt
  · exact FiniteMeasure.tendsto_normalize_of_tendsto
      (continuous_id.add continuous_const).continuousAt
      (finiteMeasure_add_anchor_ne_zero a μ)

/-- The coordinates recover the full weak topology, including at the zero measure. -/
theorem isInducing_finiteMeasureCoordinates (a : E) :
    _root_.Topology.IsInducing (finiteMeasureCoordinates a) := by
  apply _root_.Topology.isInducing_iff_nhds.mpr
  intro μ
  apply le_antisymm
  · exact (continuous_finiteMeasureCoordinates a).continuousAt.le_comap
  · have hmap : Tendsto (finiteMeasureCoordinates a)
        (comap (finiteMeasureCoordinates a) (𝓝 (finiteMeasureCoordinates a μ)))
        (𝓝 (finiteMeasureCoordinates a μ)) := tendsto_comap
    have hplus : Tendsto (fun ν : FiniteMeasure E => ν + finiteMeasureAnchor a)
        (comap (finiteMeasureCoordinates a) (𝓝 (finiteMeasureCoordinates a μ)))
        (𝓝 (μ + finiteMeasureAnchor a)) :=
      (FiniteMeasure.tendsto_normalize_iff_tendsto (finiteMeasure_add_anchor_ne_zero a μ)).mp
        ⟨(continuous_snd.tendsto _).comp hmap, (continuous_fst.tendsto _).comp hmap⟩
    simpa [Filter.Tendsto] using (finiteMeasure_tendsto_add_iff (finiteMeasureAnchor a)).mp hplus

end Nonempty

/-- Finite Borel measures on a separable metrizable space are metrizable for their
existing weak topology. No new topology is assigned to the carrier. -/
theorem finiteMeasure_metrizable [MetrizableSpace E] [SeparableSpace E] :
    MetrizableSpace (FiniteMeasure E) := by
  cases isEmpty_or_nonempty E with
  | inl h =>
    let := h
    let : Subsingleton (FiniteMeasure E) := FiniteMeasure.toMeasure_injective.subsingleton
    infer_instance
  | inr h =>
    let := h
    exact (isInducing_finiteMeasureCoordinates (Classical.arbitrary E)).isEmbedding.metrizableSpace

/-- Finite measures concentrated on a fixed measurable support set. -/
abbrev SupportedFiniteMeasure (K : Set E) : Type _ :=
  {μ : FiniteMeasure E | (μ : Measure E) Kᶜ = 0}

/-- All finite measures on a fixed compact support form a sigma compact subspace. -/
theorem supportedFiniteMeasure_sigmaCompact [T2Space E] {K : Set E} (hK : IsCompact K) :
    SigmaCompactSpace (SupportedFiniteMeasure K) := by
  apply isSigmaCompact_iff_sigmaCompactSpace.mp
  have he : {μ : FiniteMeasure E | (μ : Measure E) Kᶜ = 0} =
      ⋃ n : ℕ, {μ : FiniteMeasure E | μ.mass ≤ (n : ℝ≥0) ∧ μ Kᶜ = 0} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hμ
      obtain ⟨n, hn⟩ := exists_nat_ge μ.mass
      exact ⟨n, hn, (FiniteMeasure.null_iff_toMeasure_null μ Kᶜ).mpr hμ⟩
    · rintro ⟨n, hn, hμ⟩
      exact (FiniteMeasure.null_iff_toMeasure_null μ Kᶜ).mp hμ
  rw [he]
  exact isSigmaCompact_iUnion_of_isCompact _
    (fun n => isCompact_setOfPred_finiteMeasure_le_of_isCompact (n : ℝ≥0) hK)

/-- Fixed compact support gives second countability of the actual weak subspace. -/
theorem supportedFiniteMeasure_secondCountable [MetrizableSpace E] [SeparableSpace E]
    {K : Set E} (hK : IsCompact K) :
    SecondCountableTopology (SupportedFiniteMeasure K) := by
  let : MetrizableSpace (FiniteMeasure E) := finiteMeasure_metrizable
  let : SigmaCompactSpace (SupportedFiniteMeasure K) := supportedFiniteMeasure_sigmaCompact hK
  let := TopologicalSpace.metrizableSpaceMetric (SupportedFiniteMeasure K)
  exact EMetric.secondCountable_of_sigmaCompact _

end WP.Probability
