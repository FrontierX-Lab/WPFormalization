import Papers.WP.Proof.Analysis.Painleve.MirrorEnergySolution
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalUniqueness

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- Original PI uniqueness as equality of genuine analytic germs, retaining the
actual derivative and the original differential equation. -/
theorem eq_germ_of_pi_cauchy_data {u v : ℂ → ℂ} {p : ℂ}
    (hu : AnalyticAt ℂ u p) (hv : AnalyticAt ℂ v p)
    (huode : ∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hvode : ∀ᶠ z in 𝓝 p, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z)
    (h₀ : u p = v p) (h₁ : deriv u p = deriv v p) : u =ᶠ[𝓝 p] v := by
  have hevent : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ u z ∧ AnalyticAt ℂ v z ∧
      deriv (deriv u) z = 6 * u z ^ 2 - 6 * z ∧
      deriv (deriv v) z = 6 * v z ^ 2 - 6 * z := by
    filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt, huode, hvode]
      with z h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  have heq := PainleveLocal.eqOn_ball_of_initial_eq hr
    (fun z hz => (hball (Metric.mem_ball.mp hz)).1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.2.1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.2.2) h₀ h₁
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds p hr) heq

/-- An actual energy-controlled PI germ continues to a uniformly sized
meromorphic disk and has smaller absolute value on its whole inner circle.
The continuation is identified with the original germ, rather than merely
constructing an unrelated solution of the same equation. -/
theorem exists_uniform_meromorphic_continuation_of_germ (B E : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (p : ℂ) (u : ℂ → ℂ),
      ‖p‖ ≤ B → AnalyticAt ℂ u p →
      (∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) →
      ‖u p‖ = (s ^ 2)⁻¹ → ‖energy p (u p) (deriv u p)‖ * s ^ 2 ≤ E →
      ∃ U : ℂ → ℂ,
        MeromorphicOn U (Metric.ball p (4*s)) ∧ AnalyticAt ℂ U p ∧
        U =ᶠ[𝓝 p] u ∧
        (∀ z ∈ Metric.ball p (4*s), AnalyticAt ℂ U z →
          deriv (deriv U) z = 6 * U z ^ 2 - 6 * z) ∧
        ∀ z : ℂ, dist z p = 3*s → ‖U z‖ < ‖u p‖ := by
  obtain ⟨s₀, hp, hsolution⟩ := exists_meromorphic_disk_of_scaled_energy B E hB hE
  refine ⟨s₀, hp, ?_⟩
  intro s hs hsmall p u hpB hu hode hnorm henergy
  obtain ⟨U, hmer, ha, hvalue, hvelocity, hUode, hcircle⟩ :=
    hsolution s hs hsmall p (u p) (deriv u p) hpB hnorm henergy
  have hUode' : ∀ᶠ z in 𝓝 p, deriv (deriv U) z = 6 * U z ^ 2 - 6 * z := by
    filter_upwards [Metric.ball_mem_nhds p (show 0 < 4*s by positivity),
      ha.eventually_analyticAt] with z hz haz
    exact hUode z hz haz
  refine ⟨U, hmer, ha, eq_germ_of_pi_cauchy_data ha hu hUode' hode hvalue hvelocity,
    hUode, ?_⟩
  intro z hz
  rw [hnorm]
  exact hcircle z hz

end WP.Analysis.PainleveMirror
