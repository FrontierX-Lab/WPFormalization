import Papers.WP.Proof.Local.FactorialGroup.PrimitiveCap
import Papers.WP.Proof.Local.WindowProbability.BallLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.FactorialGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective WP.V5.Local.WindowProbability
open WP.V5.Local.Factorial.TVProof WP.V5.Local.Statements

/-- The real bounded-factorial inversion to primitive Cauchy step: the cap is
produced uniformly from the actual primitive bound, before the laws/tests.
Zero radius is discharged internally; only positive windows/orders require
statistical estimates. There is no incoming cap or process-limit law field. -/
theorem actual_primitive_cauchy_of_factorial_cauchy (ρ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hF : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l → totalVariationDistance
        (expectedFactorialMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)
        (expectedFactorialMeasure ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)<ε) :
    ∀ N : ℕ, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))<ε := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  intro N
  by_cases hN : N=0
  · subst N
    intro ε hε
    refine ⟨0,fun k l _ _ => ?_⟩
    simp only [Nat.cast_zero,primitive_law_zero]
    have he : totalVariationDistance (Measure.dirac (emptyConfiguration : Configuration PSL2))
        (Measure.dirac emptyConfiguration)=0 := (event_tv_eq_zero_iff _ _).mpr rfl
    rw [he]
    exact hε
  · obtain ⟨M,hM⟩ := exists_common_actual_primitive_cap N
    have hp (k : ℕ) : IsProbabilityMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) :=
      (Measure.isProbabilityMeasure_map_iff
        (WP.V5.Local.SamplingFamily.measurable_primitiveConfigurationExact (N : ℝ)).aemeasurable).mpr (hρ k)
    apply factorial_cauchy_implies_law_cauchy
      (fun k => (ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) hp M
      (fun k => actual_primitive_law_cap (ρ k) N M hM)
    intro j hj
    exact hF N (Nat.pos_of_ne_zero hN) j (Finset.mem_Icc.mp hj).1

/-- Original factorial Cauchy estimates alone now feed the real unique-group
and same-whole-ball construction; the paper's estimates remain visible. -/
theorem factorial_cauchy_actual_group_and_ball_limit (C : QuotientClassicalGeometry)
    (ρ : ℕ → Measure SurfaceGroup) (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hF : ∀ N : ℕ, 0<N → ∀ j : ℕ, 1≤j → ∀ ε : ℝ, 0<ε →
      ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l → totalVariationDistance
        (expectedFactorialMeasure ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)
        (expectedFactorialMeasure ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) j)<ε) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
      (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => quotientBall C Γ r))
        (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0) :=
  primitive_cauchy_actual_group_and_ball_limit C ρ hρ
    (actual_primitive_cauchy_of_factorial_cauchy ρ hρ hF)
end WP.V5.Local.FactorialGroup
