import Papers.WP.Proof.Local.PrimitiveRecovery.WindowEvents
import Papers.WP.Proof.Local.FactorialGroup.PrimitiveCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
namespace WP.V5.Local.PrimitiveRecovery
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.FactorialGroup

/-- Finiteness for every real window and every actual group-probability law,
including the reconstructed non-cofinite limit. The cap is genuinely supplied
by the source-uniform primitive theorem, not an incoming moment bound. -/
theorem actual_expected_factorial_finite (ρ : Measure SurfaceGroup) [IsProbabilityMeasure ρ]
    (R : ℝ) (j : ℕ) :
    IsFiniteMeasure (expectedFactorialMeasure (ρ.map (fun Γ => primitiveConfigurationExact Γ R)) j) := by
  obtain ⟨N,hN⟩ := exists_nat_ge R
  obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap N
  have hb (Γ : SurfaceGroup) : (primitiveConfigurationExact Γ R).atoms.card≤M := by
    apply (Finset.card_le_card ?_).trans (hM Γ)
    intro a ha
    have hp := (mem_primitiveConfigurationExact Γ R a).mp ha
    exact (mem_primitiveConfigurationExact Γ (N : ℝ) a).mpr ⟨hp.1,hp.2.trans hN⟩
  let ν := ρ.map (fun Γ => primitiveConfigurationExact Γ R)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable).mpr inferInstance
  have hc : ∀ᵐ q ∂ν, q.atoms.card≤M := by
    apply (ae_map_iff (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact R).aemeasurable
      (measurableSet_configuration_cap M)).mpr
    exact ae_of_all _ hb
  exact expectedFactorialMeasure_finite ν M hc j

/-- The exact paper test-domain handoff. A common explicit scalar expression
L(f), uniformly approximated for ALL bounded Borel WindowTuple tests of norm
at most one, gives TV-Cauchy of the ORIGINAL actual factorial measures.
There is no beta measure, process law, or desired Source/F field in this step;
the uniform statistical estimate remains an explicit paper-OWN premise. -/
theorem uniform_window_reference_implies_actual_factorial_tv_cauchy
    (ρ : ℕ → Measure SurfaceGroup) (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (R : ℝ) (j : ℕ) (L : (WindowTuple R j → ℝ) → ℝ)
    (hL : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ f : WindowTuple R j → ℝ, Measurable f → (∀ a, ‖f a‖≤1) →
      |(∫ a, extendWindowTest f a ∂expectedFactorialMeasure
        ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j)-L f|<ε) :
    ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l → totalVariationDistance
      (expectedFactorialMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j)
      (expectedFactorialMeasure ((ρ l).map (fun Γ => primitiveConfigurationExact Γ R)) j)<ε := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let μ : ℕ → Measure (Fin j → PSL2) := fun k => expectedFactorialMeasure
    ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j
  let (k : ℕ) : IsFiniteMeasure (μ k) := actual_expected_factorial_finite (ρ k) R j
  apply uniform_event_reference_implies_tv_cauchy μ (fun S => L (windowEventTest R j S))
  intro ε hε
  obtain ⟨K,hK⟩ := hL ε hε
  refine ⟨K,fun k hk S hS => ?_⟩
  have h := hK k hk (windowEventTest R j S) (windowEventTest_measurable R j S hS)
    (windowEventTest_norm_le_one R j S)
  rw [integral_windowEventTest R j (μ k)
    (actual_expected_factorial_supported_window (ρ k) R j) S hS] at h
  exact h
end WP.V5.Local.PrimitiveRecovery
