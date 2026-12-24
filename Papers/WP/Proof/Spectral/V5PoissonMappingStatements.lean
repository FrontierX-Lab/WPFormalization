import Papers.WP.Proof.Probability.PointMeasureMapping
import Papers.WP.Proof.Probability.PoissonDiffuse

/-! The general mapping/void input, using the shared all-finite-intensity PPP
predicate. A merely measurable map need not map every locally finite point
measure to one, so a measurable transport with the correct almost-sure measure
identity is a conclusion, not an assumed globally defined pushforward field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open WP.Probability MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
universe u v

/-- Universal Poisson mapping, including multiplicities, finite-window voids,
and simplicity precisely when the pushed-forward intensity is diffuse.
The function beta here is the ordinary arbitrary map in the general classical
theorem; it is not a replacement for the actual funnel ground-state energy. -/
theorem poisson_mapping_void
    (E : Type u) (F : Type v)
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
    [LocallyCompactSpace F] [SecondCountableTopology F]
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (Q : ProbabilityMeasure (PointMeasure E))
    (hQ : IsPoissonPointProcessLawAllFinite E ν Q)
    (β : E → F) (hβ : Measurable β)
    [hpush : IsFiniteMeasureOnCompacts (Measure.map β ν)] :
    ∃ T : PointMeasure E → PointMeasure F,
      ∃ R : ProbabilityMeasure (PointMeasure F),
        Measurable T ∧ HasLaw T R Q ∧
        (∀ᵐ ξ ∂(Q : Measure (PointMeasure E)),
          (T ξ).toMeasure = Measure.map β ξ.toMeasure) ∧
        IsPoissonPointProcessLawAllFinite F (Measure.map β ν) R ∧
        (∀ B : Set F, MeasurableSet B → (Measure.map β ν) B < ⊤ →
          (R : Measure (PointMeasure F)) {ξ | ξ.toMeasure B = 0} =
            ENNReal.ofReal (Real.exp (-((Measure.map β ν) B).toReal))) ∧
        (NullSingletonClass (Measure.map β ν) →
          ∀ᵐ ξ ∂(R : Measure (PointMeasure F)),
            ∀ x : F, ξ.toMeasure {x} ≤ 1) := by
  obtain ⟨T,R,hT,hLaw,hMap,hR⟩ := poisson_mapping_allFinite ν Q hQ β hβ
  refine ⟨T,R,hT,hLaw,hMap,hR,allFinite_poisson_void_probability _ R hR,?_⟩
  intro h
  let : NullSingletonClass (Measure.map β ν) := h
  exact poisson_singleton_le_one_ae _ R
    ((poissonPointProcessLaw_allFinite_iff_relCompact F _ R).mp hR)

end WP.V5.Task2.CriticalMoving
