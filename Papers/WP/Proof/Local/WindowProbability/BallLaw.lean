import Papers.WP.Proof.Local.WindowProbability.GroupLimit
import Papers.WP.Proof.Local.FullWindowProjective.BallComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter
open scoped Topology NNReal
namespace WP.V5.Local.WindowProbability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective WP.V5.Local.Statements
open WP.V5.Local.Factorial.TVProof

theorem actual_ball_laws_tv_converge (C : QuotientClassicalGeometry)
    (ρ : ℕ → Measure SurfaceGroup) [∀ k, IsFiniteMeasure (ρ k)]
    (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (ht : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) (r : ℝ≥0) :
    Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => quotientBall C Γ r))
      (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (4*(r : ℝ))
  exact squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
    (fun k => ball_law_tv_le_full_window_tv C (ρ k) η N r hN) (ht N)

theorem primitive_cauchy_actual_group_and_ball_limit (C : QuotientClassicalGeometry)
    (ρ : ℕ → Measure SurfaceGroup) (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hC : ∀ N : ℕ, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) < ε) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
      (∀ N : ℕ, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) ∧
      ∀ r : ℝ≥0, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => quotientBall C Γ r))
        (η.map (fun Γ => quotientBall C Γ r))) atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  obtain ⟨η,hη,ht⟩ := exists_actual_group_tv_limit_of_primitive_cauchy ρ hρ hC
  let : IsProbabilityMeasure η := hη
  exact ⟨η,hη,ht,actual_ball_laws_tv_converge C ρ η ht⟩
end WP.V5.Local.WindowProbability
