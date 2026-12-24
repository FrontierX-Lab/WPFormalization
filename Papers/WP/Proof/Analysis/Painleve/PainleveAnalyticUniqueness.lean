import Papers.WP.Proof.Analysis.Painleve.PainleveLocalUniqueness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace WP.Analysis.PainleveLocal
open Set Filter
open scoped Topology

/-- Actual holomorphic PI solutions on an open connected domain are determined
by the two Cauchy data at any one point of that domain. -/
theorem eqOn_open_connected_of_initial_eq {u v : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U)
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hvode : ∀ z ∈ U, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z)
    (h₀ : u z₀ = v z₀) (h₁ : deriv u z₀ = deriv v z₀) : Set.EqOn u v U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have he := eqOn_ball_of_initial_eq hr (hu.mono hball) (hv.mono hball)
    (fun z hz => huode z (hball hz)) (fun z hz => hvode z (hball hz)) h₀ h₁
  exact hu.eqOn_of_preconnected_of_eventuallyEq hv hUc hz₀
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) he)

/-- Recenter the actual analytic solution at an arbitrary point of an open convex
PI domain. It agrees with the old solution on the entire overlap, not merely at
the recentering point. -/
theorem solution_eqOn_convex_overlap {u : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hz₀ : z₀ ∈ U)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    EqOn u (solution z₀ (u z₀) (deriv u z₀))
      (U ∩ Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀))) := by
  apply eqOn_open_connected_of_initial_eq (hU.inter Metric.isOpen_ball)
    (hUc.inter (convex_ball z₀ _)).isPreconnected
    (show z₀ ∈ U ∩ Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀)) from
      ⟨hz₀, by simpa using radius_pos z₀ (u z₀) (deriv u z₀)⟩)
    (hu.mono inter_subset_left)
    ((solution_analytic z₀ (u z₀) (deriv u z₀)).mono inter_subset_right)
    (fun z hz => huode z hz.1)
    (fun _ hz => solution_ode hz.2)
  · simp only [solution_value]
  · simp only [solution_deriv_value]

end WP.Analysis.PainleveLocal
