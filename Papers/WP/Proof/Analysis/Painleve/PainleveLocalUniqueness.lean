import Papers.WP.Proof.Analysis.Painleve.PainleveLocalODE
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace WP.Analysis.PainleveLocal
open Filter
open scoped Topology

theorem iteratedDeriv_second (u : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (deriv (deriv u)) = iteratedDeriv (n + 2) u := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply]

/-- The ODE determines each higher jet from strictly lower jets. -/
theorem ode_jet_recursion {u : ℂ → ℂ} {z₀ : ℂ} (hu : AnalyticAt ℂ u z₀)
    (hode : ∀ᶠ z in 𝓝 z₀, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) (n : ℕ) :
    iteratedDeriv (n + 2) u z₀ =
      6 * (∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        iteratedDeriv j u z₀ * iteratedDeriv (n - j) u z₀) -
      6 * iteratedDeriv n (fun z : ℂ => z) z₀ := by
  have huC : ContDiffAt ℂ n u z₀ := hu.contDiffAt
  have he := Filter.EventuallyEq.iteratedDeriv_eq n hode
  rw [iteratedDeriv_second] at he
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at he
  simp only [pow_two] at he
  rw [iteratedDeriv_fun_mul hu.contDiffAt hu.contDiffAt] at he
  exact he

theorem all_jets_equal {u v : ℂ → ℂ} {z₀ : ℂ}
    (hu : AnalyticAt ℂ u z₀) (hv : AnalyticAt ℂ v z₀)
    (huode : ∀ᶠ z in 𝓝 z₀, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hvode : ∀ᶠ z in 𝓝 z₀, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z)
    (h₀ : u z₀ = v z₀) (h₁ : deriv u z₀ = deriv v z₀) (n : ℕ) :
    iteratedDeriv n u z₀ = iteratedDeriv n v z₀ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact h₀
    rcases n with _ | n
    · simpa only [Nat.zero_add, iteratedDeriv_one] using h₁
    change iteratedDeriv (n + 2) u z₀ = iteratedDeriv (n + 2) v z₀
    rw [ode_jet_recursion hu huode, ode_jet_recursion hv hvode]
    congr 2
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    rw [ih j (by omega), ih (n - j) (by omega)]

/-- Holomorphic solutions with matching Cauchy data agree on their common disk.
This is a genuine local uniqueness theorem, not an assumption on a future GIKM package. -/
theorem eqOn_ball_of_initial_eq {u v : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : AnalyticOnNhd ℂ u (Metric.ball z₀ r))
    (hv : AnalyticOnNhd ℂ v (Metric.ball z₀ r))
    (huode : ∀ z ∈ Metric.ball z₀ r, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hvode : ∀ z ∈ Metric.ball z₀ r, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z)
    (h₀ : u z₀ = v z₀) (h₁ : deriv u z₀ = deriv v z₀) :
    Set.EqOn u v (Metric.ball z₀ r) := by
  have hc : z₀ ∈ Metric.ball z₀ r := by simpa using hr
  have huf : ∀ᶠ z in 𝓝 z₀, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hc) huode
  have hvf : ∀ᶠ z in 𝓝 z₀, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hc) hvode
  intro z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hu.differentiableOn,
    ← Complex.taylorSeries_eq_on_ball' hz hv.differentiableOn]
  apply tsum_congr
  intro n
  rw [all_jets_equal (hu z₀ hc) (hv z₀ hc) huf hvf h₀ h₁ n]

/-- The explicitly constructed branch is the unique holomorphic solution on its
whole guaranteed disk for the given two complex initial values. -/
theorem solution_unique {z₀ a b : ℂ} {v : ℂ → ℂ}
    (hv : AnalyticOnNhd ℂ v (Metric.ball z₀ (radius z₀ a b)))
    (hvode : ∀ z ∈ Metric.ball z₀ (radius z₀ a b),
      deriv (deriv v) z = 6 * v z ^ 2 - 6 * z)
    (h₀ : v z₀ = a) (h₁ : deriv v z₀ = b) :
    Set.EqOn v (solution z₀ a b) (Metric.ball z₀ (radius z₀ a b)) := by
  apply eqOn_ball_of_initial_eq (radius_pos z₀ a b) hv (solution_analytic z₀ a b)
    hvode (fun _ hz => solution_ode hz)
  · rw [solution_value]; exact h₀
  · rw [solution_deriv_value]; exact h₁

end WP.Analysis.PainleveLocal
