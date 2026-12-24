import Papers.WP.Proof.Local.WindowProbability.Classical.ConfigurationSpace
import Papers.WP.Proof.Local.WindowProbability.Classical.TVCompleteness
import Papers.WP.Proof.Local.FullWindowProjective.TVLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.WindowProbability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective

/-- The statistical Cauchy estimate is visibly an INPUT. Actual primitive
configurations are converted to FULL windows by the previously proved decoder;
the ordinary TV theorem constructs each marginal, not a desired group law. -/
theorem exists_full_window_tv_limits_of_primitive_cauchy (ρ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hC : ∀ N : ℕ, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) < ε) :
    ∃ ν : ℕ → Measure (Configuration PSL2), (∀ N, IsProbabilityMeasure (ν N)) ∧
      ∀ N, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => actualFullWindow Γ N)) (ν N)) atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let : StandardBorelSpace (Configuration PSL2) := Classical.actualConfiguration_standardBorel
  have he (N : ℕ) : ∃ ν : Measure (Configuration PSL2), IsProbabilityMeasure ν ∧
      Tendsto (fun k => totalVariationDistance ((ρ k).map (fun Γ => actualFullWindow Γ N)) ν) atTop (𝓝 0) := by
    apply Classical.probability_tv_complete (Configuration PSL2)
      (fun k => (ρ k).map (fun Γ => actualFullWindow Γ N))
    · intro k
      exact (Measure.isProbabilityMeasure_map_iff (measurable_actual_full_window N).aemeasurable).mpr (hρ k)
    · exact full_window_cauchy_of_primitive_cauchy ρ N (hC N)
  choose ν hp ht using he
  exact ⟨ν,hp,ht⟩
end WP.V5.Local.WindowProbability
