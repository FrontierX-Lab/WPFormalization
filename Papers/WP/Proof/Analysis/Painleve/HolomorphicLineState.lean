import Papers.WP.Proof.Analysis.Painleve.PainleveLineUniqueness
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalODE
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Filter
open scoped Topology

/-- The actual value and actual complex derivative of a holomorphic function
restricted to a complex line form its real-time state. -/
def holomorphicLineState (f : ℂ → ℂ) (z₀ d : ℂ) (t : ℝ) : ℂ × ℂ :=
  (f (z₀+(t : ℂ)*d),deriv f (z₀+(t : ℂ)*d))

theorem holomorphicLineState_hasDerivAt {f : ℂ → ℂ} {z₀ d : ℂ} {t : ℝ}
    (hf : AnalyticAt ℂ f (z₀+(t : ℂ)*d))
    (hode : deriv (deriv f) (z₀+(t : ℂ)*d)=6*f (z₀+(t : ℂ)*d)^2-6*(z₀+(t : ℂ)*d)) :
    HasDerivAt (holomorphicLineState f z₀ d)
      (lineField z₀ d t (holomorphicLineState f z₀ d t)) t := by
  have hz : HasDerivAt (fun s : ℝ => z₀+(s : ℂ)*d) d t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add z₀
  have hu := hf.differentiableAt.hasDerivAt.scomp t hz
  have hv := hf.deriv.differentiableAt.hasDerivAt.scomp t hz
  rw [hode] at hv
  exact hu.prodMk hv

/-- Real original-ODE uniqueness identifies a trajectory with a given genuine
holomorphic PI solution on every common closed interval. -/
theorem eqOn_holomorphicLineState {α : ℝ → ℂ × ℂ} {f : ℂ → ℂ} {z₀ d : ℂ}
    {a b c : ℝ} {U : Set ℂ} (hc : c∈Icc a b)
    (hα : ∀ t∈Icc a b, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc a b) t)
    (hf : AnalyticOnNhd ℂ f U)
    (hode : ∀ z∈U, deriv (deriv f) z=6*f z^2-6*z)
    (hmap : ∀ t∈Icc a b, z₀+(t : ℂ)*d∈U)
    (heq : α c=holomorphicLineState f z₀ d c) :
    EqOn α (holomorphicLineState f z₀ d) (Icc a b) := by
  apply line_solution_unique_on_Icc hc hα _ heq
  intro t ht
  exact (holomorphicLineState_hasDerivAt (hf _ (hmap t ht)) (hode _ (hmap t ht))).hasDerivWithinAt

/-- Every actual real PI trajectory agrees locally, including at one-sided
endpoints, with the independently constructed complex analytic Cauchy solution. -/
theorem locally_eq_actual_holomorphic_solution {α : ℝ → ℂ × ℂ} {z₀ d : ℂ} {a b c : ℝ}
    (hc : c∈Icc a b)
    (hα : ∀ t∈Icc a b, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc a b) t) :
    let p := z₀+(c : ℂ)*d
    let f := PainleveLocal.solution p (α c).1 (α c).2
    α =ᶠ[𝓝[Icc a b] c] holomorphicLineState f z₀ d := by
  dsimp only
  let p := z₀+(c : ℂ)*d
  let f := PainleveLocal.solution p (α c).1 (α c).2
  let r : ℝ := PainleveLocal.radius p (α c).1 (α c).2
  have hr : 0<r := PainleveLocal.radius_pos p (α c).1 (α c).2
  have hbase : Continuous (fun t : ℝ => z₀+(t : ℂ)*d) := by fun_prop
  have hevent : ∀ᶠ t : ℝ in 𝓝 c, z₀+(t : ℂ)*d∈Metric.ball p r :=
    hbase.continuousAt (Metric.ball_mem_nhds p hr)
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp hevent
  apply Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds c hε)) self_mem_nhdsWithin)
  intro t ht
  have hct : c∈Icc (min c t) (max c t) := ⟨min_le_left _ _,le_max_left _ _⟩
  have htt : t∈Icc (min c t) (max c t) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hsub : Icc (min c t) (max c t) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hc.1 ht.2.1) (max_le hc.2 ht.2.2)
  have hmap : ∀ s∈Icc (min c t) (max c t), z₀+(s : ℂ)*d∈Metric.ball p r := by
    intro s hs
    apply heps
    have hcs : s∈Metric.ball c ε := by
      rcases le_total c t with hct|htc
      · rw [min_eq_left hct,max_eq_right hct] at hs
        exact (convex_ball c ε).ordConnected.out (Metric.mem_ball_self hε) ht.1 hs
      · rw [min_eq_right htc,max_eq_left htc] at hs
        exact (convex_ball c ε).ordConnected.out ht.1 (Metric.mem_ball_self hε) hs
    exact Metric.mem_ball.mp hcs
  have heq : α c=holomorphicLineState f z₀ d c := by
    simp only [holomorphicLineState,f,p,PainleveLocal.solution_value,PainleveLocal.solution_deriv_value,Prod.mk.eta]
  exact eqOn_holomorphicLineState hct (fun s hs => (hα s (hsub hs)).mono hsub)
    (PainleveLocal.solution_analytic p (α c).1 (α c).2)
    (fun _ hz => PainleveLocal.solution_ode hz) hmap heq htt

end WP.Analysis.PainleveCutoff
