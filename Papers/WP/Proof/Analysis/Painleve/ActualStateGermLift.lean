import Papers.WP.Proof.Analysis.Painleve.HolomorphicLineState
import Papers.WP.Proof.Analysis.Painleve.RegularGermData
import Papers.WP.Proof.Analysis.Painleve.GermSectionContinuity

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Filter PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology

/-- The actual analytic Cauchy germ selected by an actual real state trajectory. -/
def stateGerm (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) : SolutionGerm :=
  finiteData (z₀+(t : ℂ)*d) (α t).1 (α t).2

theorem stateGerm_point (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) :
    (stateGerm z₀ d α t).point=z₀+(t : ℂ)*d := rfl

theorem stateGerm_value (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) :
    value (stateGerm z₀ d α t)=(α t).1 := finiteData_value _ _ _

theorem stateGerm_slope (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) :
    slope (stateGerm z₀ d α t)=(α t).2 := finiteData_slope _ _ _

theorem stateGerm_regular (z₀ d : ℂ) (α : ℝ → ℂ × ℂ) (t : ℝ) :
    Regular (stateGerm z₀ d α t) := finiteData_regular _ _ _

/-- The original real PI state equation forces the associated actual analytic
germs to form a continuous lift, including both closed-interval endpoints. -/
theorem stateGerm_continuousOn {α : ℝ → ℂ × ℂ} {z₀ d : ℂ} {a b : ℝ}
    (hα : ∀ t∈Icc a b, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc a b) t) :
    ContinuousOn (stateGerm z₀ d α) (Icc a b) := by
  apply continuousOn_of_local_sections
  · change ContinuousOn (fun t : ℝ => z₀+(t : ℂ)*d) (Icc a b)
    fun_prop
  intro c hc
  let p := z₀+(c : ℂ)*d
  let f := PainleveLocal.solution p (α c).1 (α c).2
  let r : ℝ := PainleveLocal.radius p (α c).1 (α c).2
  have hr : 0<r := PainleveLocal.radius_pos p (α c).1 (α c).2
  have hana : AnalyticOnNhd ℂ f (Metric.ball p r) := PainleveLocal.solution_analytic p (α c).1 (α c).2
  have hode : ∀ z∈Metric.ball p r, deriv (deriv f) z=6*f z^2-6*z := fun _ hz => PainleveLocal.solution_ode hz
  have hvalid : ∀ z∈Metric.ball p r, Valid f z := fun _ hz => valid_of_analytic_pi Metric.isOpen_ball hana hode hz
  have hp : p∈Metric.ball p r := Metric.mem_ball_self hr
  have hcenter : stateGerm z₀ d α c∈sectionSet f (Metric.ball p r) := by
    have h := finiteData_mem_section (hvalid p hp) (hana p hp) hp
    simpa only [stateGerm,f,p,PainleveLocal.solution_value,PainleveLocal.solution_deriv_value] using h
  refine ⟨f,Metric.ball p r,hcenter,?_⟩
  have heq : α =ᶠ[𝓝[Icc a b] c] holomorphicLineState f z₀ d := locally_eq_actual_holomorphic_solution hc hα
  have hbase : Continuous (fun t : ℝ => z₀+(t : ℂ)*d) := by fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝[Icc a b] c, z₀+(t : ℂ)*d∈Metric.ball p r :=
    hbase.continuousAt.continuousWithinAt (Metric.ball_mem_nhds p hr)
  filter_upwards [heq,hnear] with t ht hz
  change finiteData (z₀+(t : ℂ)*d) (α t).1 (α t).2∈sectionSet f (Metric.ball p r)
  rw [ht]
  exact finiteData_mem_section (hvalid _ hz) (hana _ hz) hz

end WP.Analysis.PainleveCutoff
