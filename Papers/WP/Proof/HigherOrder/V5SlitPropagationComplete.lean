import Papers.WP.Proof.HigherOrder.V5SlitThreeHarmonicMeasures
import Papers.WP.Proof.HigherOrder.V5SharpSlitFourRadius

set_option maxHeartbeats 1200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter InnerProductSpace
open WP.V5.Task2.HigherOrder.Repr2
open scoped Topology

/-- Every original finite Green, harmonic-measure and radius4T propagation
clause. Only the ordinary sourced harmonic weak maximum principle is deferred. -/
theorem slit_propagation_complete_proved :
    (∀ w : ℂ, ‖w‖ ≤ 1 → slitGreen w ≤ Real.log (1+Real.sqrt 2)) ∧
    (∀ w : ℂ, ‖w‖ = 4 → Real.log (4+Real.sqrt 15) ≤ slitGreen w) ∧
    Real.log (1+Real.sqrt 2)/Real.log (4+Real.sqrt 15) < 1/2 ∧
    (∀ ω : ℂ → ℝ, SlitDirichletWeight 4 1 ω →
      ∀ w : ℂ, ‖w‖ ≤ 1 → 1/2 ≤ ω w) ∧
    (∀ w : ℂ, ‖w‖ ≤ 2 → slitGreen w ≤ Real.log (2+Real.sqrt 5)) ∧
    (∀ w : ℂ, ‖w‖ = 16 → Real.log (16+Real.sqrt 255) ≤ slitGreen w) ∧
    1/2 < 1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ∧
    (∀ ω : ℂ → ℝ, SlitDirichletWeight 16 1 (fun w => ω (w+1)) →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
        1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ≤ ω z) ∧
    (∀ w : ℂ, ‖w‖ ≤ 3/2 → slitGreen w < Real.log 4) ∧
    (∀ w : ℂ, ‖w‖ = 4 → Real.log 7 < slitGreen w) ∧
    1/4 < 1-Real.log 4/Real.log 7 ∧
    (∀ (ρ : ℝ) (ω : ℂ → ℝ), 0 < ρ →
      SlitDirichletWeight 4 1 (fun w => ω ((ρ/2:ℝ)*w+(ρ/2:ℝ))) →
      ∀ z : ℂ, ‖z‖ ≤ ρ/4 → 1-Real.log 4/Real.log 7 ≤ ω z) ∧
    (∀ (T b B : ℝ) (f : ℂ → ℂ), 0 < T → 0 < b → b ≤ B →
      AnalyticOnNhd ℂ f (Metric.closedBall 0 (4*T)) →
      (∀ z : ℂ, ‖z‖ ≤ 4*T → ‖f z‖ ≤ B) →
      (∀ s : ℝ, |s| ≤ T → ‖f (s:ℂ)‖ ≤ b) →
      ∀ t : ℝ, |t| ≤ T → ‖f ((t:ℂ)*Complex.I)‖ ≤ Real.sqrt (b*B)) := by
  rcases slit_green_three_geometries with ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9⟩
  rcases slit_three_harmonic_measure_bounds with ⟨w1,w2,w3⟩
  exact ⟨n1,n2,n3,w1,n4,n5,n6,w2,n7,n8,n9,w3,slit_disk_four_radius⟩

end WP.HigherOrder.V5
