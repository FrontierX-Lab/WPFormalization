import Papers.WP.Proof.Analysis.Painleve.PainlevePoleODE
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace WP.Analysis.PainlevePole
open Filter
open scoped Topology

theorem regular_second_deriv_value (p c : ℂ) :
    deriv (deriv (regular p c)) p = (6 / 5 : ℂ) * p := by
  have h := (regular_deriv_series p c).hasFPowerSeriesAt.deriv
  norm_num [FormalMultilinearSeries.ofScalars_apply_eq] at h
  convert h using 1
  ring

theorem regular_third_deriv_value (p c : ℂ) :
    deriv (deriv (deriv (regular p c))) p = 6 := by
  have h := (regular_second_deriv_series p c).hasFPowerSeriesAt.deriv
  norm_num [FormalMultilinearSeries.ofScalars_apply_eq] at h
  exact h

/-- The resonant parameter is a genuine fourth derivative of the actual regular
part, not merely a formal coefficient. -/
theorem regular_fourth_deriv_value (p c : ℂ) :
    deriv (deriv (deriv (deriv (regular p c)))) p = 24 * c := by
  have h := (PainleveLocal.hasFPowerSeriesOnBall_deriv
    (regular_second_deriv_series p c)).hasFPowerSeriesAt.deriv
  norm_num [FormalMultilinearSeries.ofScalars_apply_eq] at h
  convert h using 1
  ring

theorem solution_factor (p c z : ℂ) :
    solution p c z = (z - p) ^ (-2 : ℤ) * (1 + (z - p) ^ 2 * regular p c z) := by
  by_cases hz : z = p
  · subst z
    simp [solution]
  · have hw : z - p ≠ 0 := sub_ne_zero.mpr hz
    simp only [solution, zpow_neg, zpow_ofNat]
    field_simp

theorem solution_meromorphic (p c : ℂ) :
    MeromorphicOn (solution p c) (Metric.ball p (radius p c)) := by
  intro z hz
  have hs : MeromorphicAt (fun w : ℂ => (w - p) ^ (-2 : ℤ)) z := by fun_prop
  exact hs.add (regular_analytic p c z hz).meromorphicAt

/-- The chart has a genuine double pole with unit leading coefficient. -/
theorem solution_order (p c : ℂ) :
    meromorphicOrderAt (solution p c) p = (-2 : ℤ) := by
  have hr : p ∈ Metric.ball p (radius p c) := Metric.mem_ball_self (radius_pos p c)
  refine (meromorphicOrderAt_eq_int_iff (solution_meromorphic p c p hr)).2
    ⟨fun z => 1 + (z - p) ^ 2 * regular p c z, ?_, by simp, ?_⟩
  · exact analyticAt_const.add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul (regular_analytic p c p hr))
  · exact Filter.Eventually.of_forall fun z => by simpa only [smul_eq_mul] using solution_factor p c z

theorem solution_not_analytic_at_pole (p c : ℂ) : ¬ AnalyticAt ℂ (solution p c) p := by
  intro h
  have ho := h.meromorphicOrderAt_nonneg
  rw [solution_order] at ho
  have : (0 : ℤ) ≤ -2 := by exact_mod_cast ho
  omega

/-- Along every direction approaching the pole, the rescaled actual chart tends
to one. This is a punctured limit; the value assigned at the pole is immaterial. -/
theorem solution_leading_limit (p c : ℂ) :
    Tendsto (fun z => (z - p) ^ 2 * solution p c z) (𝓝[≠] p) (𝓝 1) := by
  have hr : p ∈ Metric.ball p (radius p c) := Metric.mem_ball_self (radius_pos p c)
  have hc : ContinuousAt (fun z : ℂ => 1 + (z - p) ^ 2 * regular p c z) p :=
    (analyticAt_const.add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul
        (regular_analytic p c p hr))).continuousAt
  have he : (fun z => (z - p) ^ 2 * solution p c z) =ᶠ[𝓝[≠] p]
      fun z => 1 + (z - p) ^ 2 * regular p c z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hw : z - p ≠ 0 := sub_ne_zero.mpr hz
    rw [solution_factor]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
  apply Tendsto.congr' he.symm
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- For every complex pole position and every complex resonance parameter there
is an actual meromorphic local PI solution on an explicit positive-radius disk.
This existence statement does not classify other possible singularities. -/
theorem exists_meromorphic_pole_solution (p c : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : ℂ → ℂ,
      MeromorphicOn u (Metric.ball p r) ∧
      meromorphicOrderAt u p = (-2 : ℤ) ∧
      AnalyticOnNhd ℂ u (Metric.ball p r \ {p}) ∧
      (∀ z ∈ Metric.ball p r, z ≠ p →
        deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) ∧
      Tendsto (fun z => (z - p) ^ 2 * u z) (𝓝[≠] p) (𝓝 1) := by
  refine ⟨radius p c, radius_pos p c, solution p c, solution_meromorphic p c,
    solution_order p c, ?_, ?_, solution_leading_limit p c⟩
  · intro z hz
    exact solution_analytic hz.1 hz.2
  · exact fun z hz hzp => solution_ode hz hzp

end WP.Analysis.PainlevePole
