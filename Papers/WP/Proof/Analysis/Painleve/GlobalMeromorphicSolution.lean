import Papers.WP.Proof.Analysis.Painleve.RadialGermSection
import Papers.WP.Proof.Analysis.Painleve.FunctionOfGermSection

noncomputable section
namespace WP.Analysis.PainleveGlobal
open Set Filter PainleveGerms PainleveGerms.SolutionGerm
open scoped Topology

/-- The actual globally defined canonical meromorphic PI function obtained
from the genuine radial continuation of its initial full germ. -/
def solution (g : SolutionGerm) : ℂ → ℂ := sectionFunction (globalSection g)

theorem solution_valid (g : SolutionGerm) (p : ℂ) : Valid (solution g) p :=
  sectionFunction_valid (globalSection g) (globalSection_continuous g) (globalSection_point g) p

theorem solution_meromorphicNFOn (g : SolutionGerm) : MeromorphicNFOn (solution g) Set.univ :=
  fun p _ => (solution_valid g p).1

theorem solution_ode (g : SolutionGerm) (z : ℂ) (ha : AnalyticAt ℂ (solution g) z) :
    deriv (deriv (solution g)) z=6*solution g z^2-6*z := valid_ode (solution_valid g z) ha

theorem solution_germ (g : SolutionGerm) (z : ℂ) :
    ofFunction (solution g) z (solution_valid g z)=globalSection g z :=
  sectionFunction_germ (globalSection g) (globalSection_continuous g) (globalSection_point g) z

theorem solution_initial_germ (g : SolutionGerm) :
    ofFunction (solution g) g.point (solution_valid g g.point)=g :=
  (solution_germ g g.point).trans (globalSection_initial g)

theorem solution_value_initial (g : SolutionGerm) : solution g g.point=value g := by
  change value (globalSection g g.point)=value g
  rw [globalSection_initial]

theorem solution_deriv_initial (g : SolutionGerm) : deriv (solution g) g.point=slope g := by
  have h := sectionFunction_deriv (globalSection g) (globalSection_continuous g)
    (globalSection_point g) g.point
  rwa [globalSection_initial] at h

theorem solution_analytic_initial_iff (g : SolutionGerm) :
    AnalyticAt ℂ (solution g) g.point ↔ Regular g := by
  have h := sectionFunction_analytic_iff (globalSection g) (globalSection_continuous g)
    (globalSection_point g) g.point
  rwa [globalSection_initial] at h

/-- Every complex PI Cauchy datum is realized by an actual global canonical
meromorphic solution, analytic at the prescribed initial point. -/
theorem exists_global_cauchy_solution (p a b : ℂ) :
    ∃ f : ℂ → ℂ, MeromorphicNFOn f Set.univ ∧ AnalyticAt ℂ f p ∧
      f p=a ∧ deriv f p=b ∧
      ∀ z, AnalyticAt ℂ f z → deriv (deriv f) z=6*f z^2-6*z := by
  refine ⟨solution (finiteData p a b),solution_meromorphicNFOn _,?_,?_,?_,solution_ode _⟩
  · exact (solution_analytic_initial_iff _).mpr (finiteData_regular p a b)
  · exact (solution_value_initial _).trans (finiteData_value p a b)
  · exact (solution_deriv_initial _).trans (finiteData_slope p a b)

/-- The global continuation of actual Laurent data retains the entire original
pole germ, including its resonant parameter and canonical center value. -/
theorem solution_pole_germ (p c : ℂ) :
    solution (poleData p c) =ᶠ[𝓝 p] PainlevePole.solution p c := by
  exact (ofFunction_eq_iff (solution_valid (poleData p c) p) (pole_solution_valid p c)).mp
    (solution_initial_germ (poleData p c))

/-- The actual global continuation retains the genuine double pole. -/
theorem solution_pole_order (p c : ℂ) :
    meromorphicOrderAt (solution (poleData p c)) p=(-2 : ℤ) := by
  rw [meromorphicOrderAt_congr ((solution_pole_germ p c).filter_mono nhdsWithin_le_nhds)]
  exact PainlevePole.solution_order p c

theorem solution_pole_value (p c : ℂ) : solution (poleData p c) p=0 :=
  (solution_value_initial _).trans (poleData_value p c)

theorem solution_pole_not_analytic (p c : ℂ) : ¬AnalyticAt ℂ (solution (poleData p c)) p :=
  fun h => PainlevePole.solution_not_analytic_at_pole p c
    ((analyticAt_congr (solution_pole_germ p c)).mp h)

theorem solution_pole_leading_limit (p c : ℂ) :
    Tendsto (fun z => (z-p)^2*solution (poleData p c) z) (𝓝[≠] p) (𝓝 1) := by
  apply (PainlevePole.solution_leading_limit p c).congr'
  filter_upwards [(solution_pole_germ p c).filter_mono nhdsWithin_le_nhds] with z hz
  rw [hz]

end WP.Analysis.PainleveGlobal
