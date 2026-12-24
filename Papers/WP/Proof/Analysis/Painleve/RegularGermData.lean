import Papers.WP.Proof.Analysis.Painleve.PainleveGermInstances
import Papers.WP.Proof.Analysis.Painleve.GermCoordinates
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalUniqueness

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- An actual holomorphic PI solution gives valid germs at every point of its
open domain. -/
theorem valid_of_analytic_pi {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U)
    (hode : ∀ z∈U, deriv (deriv f) z=6*f z^2-6*z) {p : ℂ} (hp : p∈U) : Valid f p := by
  refine ⟨(hf p hp).meromorphicNFAt,?_⟩
  filter_upwards [hU.mem_nhds hp] with z hz
  exact fun _ => hode z hz

theorem finiteData_regular (p a b : ℂ) : Regular (finiteData p a b) := by
  have hm := ofFunction_mem_sectionSet (U := Set.univ) (finite_solution_valid p a b) (mem_univ p)
  apply (regular_iff_of_mem hm).mpr
  exact PainleveLocal.solution_analytic p a b p (Metric.mem_ball_self (PainleveLocal.radius_pos p a b))

theorem finiteData_slope (p a b : ℂ) : slope (finiteData p a b)=b := by
  have hm := ofFunction_mem_sectionSet (U := Set.univ) (finite_solution_valid p a b) (mem_univ p)
  exact (slope_eq_of_mem hm).trans (PainleveLocal.solution_deriv_value p a b)

/-- A regular actual PI germ is exactly the independently constructed analytic
Cauchy germ with its actual value and derivative, rather than merely a model
with matching formal coefficients. -/
theorem finiteData_eq_ofFunction {f : ℂ → ℂ} {p : ℂ} (hf : Valid f p)
    (ha : AnalyticAt ℂ f p) : finiteData p (f p) (deriv f p)=ofFunction f p hf := by
  apply (ofFunction_eq_iff (finite_solution_valid p (f p) (deriv f p)) hf).mpr
  let u := PainleveLocal.solution p (f p) (deriv f p)
  have hp : p∈Metric.ball p (PainleveLocal.radius p (f p) (deriv f p)) :=
    Metric.mem_ball_self (PainleveLocal.radius_pos p (f p) (deriv f p))
  have hevent : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ u z ∧ AnalyticAt ℂ f z ∧
      deriv (deriv u) z=6*u z^2-6*z ∧ deriv (deriv f) z=6*f z^2-6*z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp,ha.eventually_analyticAt,hf.2] with z hz hza hzode
    exact ⟨PainleveLocal.solution_analytic p (f p) (deriv f p) z hz,hza,
      PainleveLocal.solution_ode hz,hzode hza⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hevent
  have heq := PainleveLocal.eqOn_ball_of_initial_eq hr
    (fun z hz => (hball (Metric.mem_ball.mp hz)).1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.2.1)
    (fun z hz => (hball (Metric.mem_ball.mp hz)).2.2.2)
    (PainleveLocal.solution_value p (f p) (deriv f p))
    (PainleveLocal.solution_deriv_value p (f p) (deriv f p))
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds p hr) heq

theorem finiteData_mem_section {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ} (hf : Valid f p)
    (ha : AnalyticAt ℂ f p) (hp : p∈U) :
    finiteData p (f p) (deriv f p)∈sectionSet f U := by
  rw [finiteData_eq_ofFunction hf ha]
  exact ofFunction_mem_sectionSet hf hp

/-- The analytic Cauchy construction recovers an existing regular actual germ
from its canonical value and slope. -/
theorem finiteData_self (g : SolutionGerm) (hg : Regular g) :
    finiteData g.point (value g) (slope g)=g := by
  have hm : g∈sectionSet (representative g) Set.univ := ⟨mem_univ _,(representative_germ g).symm⟩
  have he := finiteData_eq_ofFunction (representative_valid g) hg
  rw [← value_eq_of_mem hm,← slope_eq_of_mem hm] at he
  apply he.trans
  exact point_injOn_sectionSet (representative g) Set.univ
    (ofFunction_mem_sectionSet (representative_valid g) (mem_univ _)) hm rfl

end WP.Analysis.PainleveGerms.SolutionGerm
