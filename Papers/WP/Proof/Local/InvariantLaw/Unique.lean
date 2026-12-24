import Papers.WP.Proof.Local.InvariantLaw.FactorialCross
import Papers.WP.Proof.Local.InvariantLaw.QuotientLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.InvariantLaw
open WP.V5.Local WP.V5.Local.Factorial WP.V5.Local.Factorial.TVProof
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FactorialGroup WP.V5.Local.WindowGroup WP.V5.Local.WindowLaw
open WP.V5.Local.WindowProjective

/-- Across two independently approximating sequences the limit law is unique
once their ORIGINAL positive factorial measures become cross-close.
The common actual cap and zero-window identity are supplied internally. -/
theorem actual_group_limits_equal_of_factorial_cross
    (ρ σ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k)) (hσ : ∀ k, IsProbabilityMeasure (σ k))
    (η θ : Measure SurfaceGroup) [IsFiniteMeasure η] [IsFiniteMeasure θ]
    (htρ : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (htσ : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((σ k).map (fun Γ => actualFullWindow Γ N))
      (θ.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (hF : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → Tendsto (fun k => totalVariationDistance
      (expectedFactorialMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)
      (expectedFactorialMeasure ((σ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j))
      atTop (𝓝 0)) : η=θ := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let (k : ℕ) : IsProbabilityMeasure (σ k) := hσ k
  apply surface_law_eq_of_full_window_laws_eq
  intro N
  have hprim : Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
      ((σ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))) atTop (𝓝 0) := by
    by_cases hN : N=0
    · subst N
      simp only [Nat.cast_zero,primitive_law_zero]
      have hz : totalVariationDistance (Measure.dirac (emptyConfiguration : Configuration PSL2))
          (Measure.dirac emptyConfiguration)=0 := (event_tv_eq_zero_iff _ _).mpr rfl
      simp only [hz]
      exact tendsto_const_nhds
    · obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap N
      have hp (k : ℕ) : IsProbabilityMeasure
          ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) :=
        (Measure.isProbabilityMeasure_map_iff
          (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N : ℝ)).aemeasurable).mpr (hρ k)
      have hq (k : ℕ) : IsProbabilityMeasure
          ((σ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) :=
        (Measure.isProbabilityMeasure_map_iff
          (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N : ℝ)).aemeasurable).mpr (hσ k)
      apply factorial_cross_tv_implies_law_cross_tv _ _ hp hq M
        (fun k => actual_primitive_law_cap (ρ k) N M hM)
        (fun k => actual_primitive_law_cap (σ k) N M hM)
      intro j hj
      exact hF N (Nat.pos_of_ne_zero hN) j (Finset.mem_Icc.mp hj).1
  have hc : Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      ((σ k).map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
      (fun k => full_window_tv_le_primitive_tv (ρ k) (σ k) N) hprim
  exact cross_tv_limits_equal _ _ _ _ (htρ N) (htσ N) hc

/-- A SAME explicit original test-mean formula gives independence of the
approximating sequence, without assuming a limiting beta process or law.
The two actual uniform paper-mean estimates remain visible premises. -/
theorem common_window_means_group_limits_unique
    (ρ σ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k)) (hσ : ∀ k, IsProbabilityMeasure (σ k))
    (η θ : Measure SurfaceGroup) [IsFiniteMeasure η] [IsFiniteMeasure θ]
    (htρ : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (htσ : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((σ k).map (fun Γ => actualFullWindow Γ N))
      (θ.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (L : (N j : ℕ) → (WindowTuple (N : ℝ) j → ℝ) → ℝ)
    (hLρ : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ f : WindowTuple (N : ℝ) j → ℝ,
        Measurable f → (∀ a, ‖f a‖≤1) →
        |(∫ a, extendWindowTest f a ∂expectedFactorialMeasure
          ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)-L N j f|<ε)
    (hLσ : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k : ℕ, K≤k → ∀ f : WindowTuple (N : ℝ) j → ℝ,
        Measurable f → (∀ a, ‖f a‖≤1) →
        |(∫ a, extendWindowTest f a ∂expectedFactorialMeasure
          ((σ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)-L N j f|<ε) : η=θ := by
  apply actual_group_limits_equal_of_factorial_cross ρ σ hρ hσ η θ htρ htσ
  intro N hN j hj
  exact common_window_reference_implies_factorial_cross_tv_zero ρ σ hρ hσ (N : ℝ) j
    (L N j) (hLρ N hN j hj) (hLσ N hN j hj)

end WP.V5.Local.InvariantLaw
