import Papers.WP.Proof.Analysis.Painleve.PainleveAnalyticGluing

noncomputable section
namespace WP.Analysis.PainleveLocal
open Set

/-- An actual continuation function, obtained by the convergent finite-data
Taylor construction at `z₀` and gluing to the old branch. -/
def recenteredContinuation (U : Set ℂ) (u : ℂ → ℂ) (z₀ : ℂ) : ℂ → ℂ :=
  glue U u (solution z₀ (u z₀) (deriv u z₀))

theorem recenteredContinuation_eqOn {U : Set ℂ} {u : ℂ → ℂ} {z₀ : ℂ} :
    EqOn (recenteredContinuation U u z₀) u U := glue_eqOn_left _ _ _

theorem recenteredContinuation_analytic {U : Set ℂ} {u : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hz₀ : z₀ ∈ U)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    AnalyticOnNhd ℂ (recenteredContinuation U u z₀)
      (U ∪ Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀))) :=
  glue_analytic hU Metric.isOpen_ball (solution_eqOn_convex_overlap hU hUc hz₀ hu huode)
    hu (solution_analytic _ _ _)

theorem recenteredContinuation_ode {U : Set ℂ} {u : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hz₀ : z₀ ∈ U)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    ∀ z ∈ U ∪ Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀)),
      deriv (deriv (recenteredContinuation U u z₀)) z =
        6 * recenteredContinuation U u z₀ z ^ 2 - 6 * z :=
  glue_ode hU Metric.isOpen_ball (solution_eqOn_convex_overlap hU hUc hz₀ hu huode)
    huode (fun _ hz => solution_ode hz)

/-- The constructive continuation agrees with its actual Taylor branch throughout
the newly attached disk, including points outside the old domain. -/
theorem recenteredContinuation_eqOn_new_disk {U : Set ℂ} {u : ℂ → ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hz₀ : z₀ ∈ U)
    (hu : AnalyticOnNhd ℂ u U)
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    EqOn (recenteredContinuation U u z₀) (solution z₀ (u z₀) (deriv u z₀))
      (Metric.ball z₀ (radius z₀ (u z₀) (deriv u z₀))) :=
  glue_eqOn_right (solution_eqOn_convex_overlap hU hUc hz₀ hu huode)

end WP.Analysis.PainleveLocal
