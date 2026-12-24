import Papers.WP.Proof.Analysis.Painleve.PainleveGermSpace
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalODE
import Papers.WP.Proof.Analysis.Painleve.PainlevePoleSingularity

noncomputable section
namespace WP.Analysis.PainleveGerms
open Set Filter
open scoped Topology

/-- Every pair of finite complex Cauchy data gives an actual valid representative. -/
theorem finite_solution_valid (p a b : ℂ) : Valid (PainleveLocal.solution p a b) p := by
  have hp : p ∈ Metric.ball p (PainleveLocal.radius p a b) :=
    Metric.mem_ball_self (PainleveLocal.radius_pos p a b)
  refine ⟨(PainleveLocal.solution_analytic p a b p hp).meromorphicNFAt, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p (PainleveLocal.radius_pos p a b)] with z hz
  exact fun _ => PainleveLocal.solution_ode hz

/-- Actual pole charts provide genuine valid germs at every pole position and
for every complex resonant parameter. -/
theorem pole_solution_valid (p c : ℂ) : Valid (PainlevePole.solution p c) p := by
  have hp : p ∈ Metric.ball p (PainlevePole.radius p c) :=
    Metric.mem_ball_self (PainlevePole.radius_pos p c)
  refine ⟨?_, ?_⟩
  · rw [meromorphicNFAt_iff_analyticAt_or]
    right
    refine ⟨PainlevePole.solution_meromorphic p c p hp, ?_, ?_⟩
    · rw [PainlevePole.solution_order]
      exact_mod_cast (show (-2 : ℤ) < 0 by norm_num)
    · simp [PainlevePole.solution]
  · filter_upwards [Metric.ball_mem_nhds p (PainlevePole.radius_pos p c)] with z hz
    intro ha
    have hzp : z ≠ p := by
      intro h
      subst z
      exact PainlevePole.solution_not_analytic_at_pole p c ha
    exact PainlevePole.solution_ode hz hzp

namespace SolutionGerm

/-- The actual continuation-space point determined by finite PI initial data. -/
def finiteData (p a b : ℂ) : SolutionGerm := ofFunction _ p (finite_solution_valid p a b)

/-- The actual continuation-space point at a genuine PI pole. -/
def poleData (p c : ℂ) : SolutionGerm := ofFunction _ p (pole_solution_valid p c)

@[simp] theorem finiteData_point (p a b : ℂ) : (finiteData p a b).point=p := rfl
@[simp] theorem poleData_point (p c : ℂ) : (poleData p c).point=p := rfl

/-- Every complex base point has actual PI germs, with no existence package assumed. -/
theorem point_surjective : Function.Surjective point := fun p => ⟨finiteData p 0 0,rfl⟩

theorem finiteData_value (p a b : ℂ) : (finiteData p a b).functionGerm.value=a :=
  PainleveLocal.solution_value p a b

theorem poleData_value (p c : ℂ) : (poleData p c).functionGerm.value=0 := by
  change PainlevePole.solution p c p=0
  simp [PainlevePole.solution]

/-- The finite-data and pole constructions are genuinely distinct germs, despite
sharing a base point and possibly the same totalized value there. -/
theorem finiteData_ne_poleData (p a b c : ℂ) : finiteData p a b ≠ poleData p c := by
  intro he
  have hg : PainleveLocal.solution p a b =ᶠ[𝓝 p] PainlevePole.solution p c :=
    (ofFunction_eq_iff (finite_solution_valid p a b) (pole_solution_valid p c)).mp he
  have ha := PainleveLocal.solution_analytic p a b p
    (Metric.mem_ball_self (PainleveLocal.radius_pos p a b))
  exact PainlevePole.solution_not_analytic_at_pole p c ((analyticAt_congr hg).mp ha)

end SolutionGerm
end WP.Analysis.PainleveGerms
