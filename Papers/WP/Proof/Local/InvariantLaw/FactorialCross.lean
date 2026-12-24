import Papers.WP.Proof.Local.InvariantLaw.CommonEvents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology BigOperators
universe u
namespace WP.V5.Local.InvariantLaw
open WP.V5.Local WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Factorial.ExpectedProof WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.PrimitiveRecovery

/-- Finite ORIGINAL factorial inversion compares two process sequences. -/
theorem factorial_cross_tv_implies_law_cross_tv
    {α : Type u} [MeasurableSpace α] [StandardBorelSpace α]
    (μ ν : ℕ → Measure (Configuration α))
    (hμ : ∀ k, IsProbabilityMeasure (μ k)) (hν : ∀ k, IsProbabilityMeasure (ν k))
    (M : ℕ) (hMμ : ∀ k, ∀ᵐ q ∂μ k, q.atoms.card≤M)
    (hMν : ∀ k, ∀ᵐ q ∂ν k, q.atoms.card≤M)
    (hF : ∀ j ∈ Finset.Icc 1 M, Tendsto (fun k => totalVariationDistance
      (expectedFactorialMeasure (μ k) j) (expectedFactorialMeasure (ν k) j)) atTop (𝓝 0)) :
    Tendsto (fun k => totalVariationDistance (μ k) (ν k)) atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (μ k) := hμ k
  let (k : ℕ) : IsProbabilityMeasure (ν k) := hν k
  let w : ℕ → ℝ := fun j => (j.factorial : ℝ)⁻¹*(2*(2 : ℝ)^j)
  have ht : Tendsto (fun k => ∑ j ∈ Finset.Icc 1 M,w j*totalVariationDistance
      (expectedFactorialMeasure (μ k) j) (expectedFactorialMeasure (ν k) j))
      atTop (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.Icc 1 M) fun j hj => tendsto_const_nhds.mul (hF j hj))
  exact squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => factorial_tv_bound (μ k) (ν k) M (hMμ k) (hMν k)) ht

/-- A common original window-test scalar formula identifies two independent
factorial approximations, with all process/support finiteness internal. -/
theorem common_window_reference_implies_factorial_cross_tv_zero
    (ρ σ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k)) (hσ : ∀ k, IsProbabilityMeasure (σ k))
    (R : ℝ) (j : ℕ) (L : (WindowTuple R j → ℝ) → ℝ)
    (hLρ : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ f : WindowTuple R j → ℝ, Measurable f → (∀ a, ‖f a‖≤1) →
      |(∫ a, extendWindowTest f a ∂expectedFactorialMeasure
        ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j)-L f|<ε)
    (hLσ : ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k : ℕ, K≤k →
      ∀ f : WindowTuple R j → ℝ, Measurable f → (∀ a, ‖f a‖≤1) →
      |(∫ a, extendWindowTest f a ∂expectedFactorialMeasure
        ((σ k).map (fun Γ => primitiveConfigurationExact Γ R)) j)-L f|<ε) :
    Tendsto (fun k => totalVariationDistance
      (expectedFactorialMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j)
      (expectedFactorialMeasure ((σ k).map (fun Γ => primitiveConfigurationExact Γ R)) j))
      atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let (k : ℕ) : IsProbabilityMeasure (σ k) := hσ k
  let μ : ℕ → Measure (Fin j → PSL2) := fun k => expectedFactorialMeasure
    ((ρ k).map (fun Γ => primitiveConfigurationExact Γ R)) j
  let ν : ℕ → Measure (Fin j → PSL2) := fun k => expectedFactorialMeasure
    ((σ k).map (fun Γ => primitiveConfigurationExact Γ R)) j
  let (k : ℕ) : IsFiniteMeasure (μ k) := actual_expected_factorial_finite (ρ k) R j
  let (k : ℕ) : IsFiniteMeasure (ν k) := actual_expected_factorial_finite (σ k) R j
  apply common_event_reference_implies_cross_tv_zero μ ν (fun S => L (windowEventTest R j S))
  · intro ε hε
    obtain ⟨K,hK⟩ := hLρ ε hε
    refine ⟨K,fun k hk S hS => ?_⟩
    have h := hK k hk (windowEventTest R j S) (windowEventTest_measurable R j S hS)
      (windowEventTest_norm_le_one R j S)
    rw [integral_windowEventTest R j (μ k)
      (actual_expected_factorial_supported_window (ρ k) R j) S hS] at h
    exact h
  · intro ε hε
    obtain ⟨K,hK⟩ := hLσ ε hε
    refine ⟨K,fun k hk S hS => ?_⟩
    have h := hK k hk (windowEventTest R j S) (windowEventTest_measurable R j S hS)
      (windowEventTest_norm_le_one R j S)
    rw [integral_windowEventTest R j (ν k)
      (actual_expected_factorial_supported_window (σ k) R j) S hS] at h
    exact h

end WP.V5.Local.InvariantLaw
