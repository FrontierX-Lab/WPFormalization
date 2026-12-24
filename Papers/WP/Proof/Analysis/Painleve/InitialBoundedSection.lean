import Papers.WP.Proof.Analysis.Painleve.LineSectionAgreement

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- Every actual regular germ has a genuine bounded regular section on some
positive-radius disk. The bound is the original value norm plus one. -/
theorem exists_initial_bounded_section (g : SolutionGerm) (hg : Regular g) :
    ∃ r>0, ∃ F : C(Metric.ball g.point r,SolutionGerm),
      (∀ z, (F z).point=(z : ℂ)) ∧
      (∀ hp : g.point∈Metric.ball g.point r, F ⟨g.point,hp⟩=g) ∧
      ∀ z, Regular (F z) ∧ ‖value (F z)‖<‖value g‖+1 := by
  let f := PainleveLocal.solution g.point (value g) (slope g)
  have hf : Valid f g.point := finite_solution_valid g.point (value g) (slope g)
  have ha : AnalyticAt ℂ f g.point := PainleveLocal.solution_analytic _ _ _ _
    (Metric.mem_ball_self (PainleveLocal.radius_pos _ _ _))
  have hbound : ∀ᶠ z in 𝓝 g.point, ‖f z‖<‖value g‖+1 := by
    have h := ha.continuousAt.norm (Iio_mem_nhds (show ‖f g.point‖<‖value g‖+1 by
      dsimp [f]; rw [PainleveLocal.solution_value]; linarith))
    exact h
  have hevent := (valid_eventually hf).and (ha.eventually_analyticAt.and hbound)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hevent
  have hvalid : ∀ z∈Metric.ball g.point r, Valid f z := fun _ hz => (hball (Metric.mem_ball.mp hz)).1
  let F : C(Metric.ball g.point r,SolutionGerm) := ⟨sectionMap f _ hvalid,continuous_sectionMap f _ hvalid⟩
  refine ⟨r,hr,F,(fun _ => rfl),?_,?_⟩
  · intro hp
    change ofFunction f g.point (hvalid g.point hp)=g
    rw [← finiteData_eq_ofFunction (hvalid g.point hp) ha]
    dsimp [f]
    rw [PainleveLocal.solution_value,PainleveLocal.solution_deriv_value]
    exact finiteData_self g hg
  · intro z
    have hm : F z∈sectionSet f (Metric.ball g.point r) := ofFunction_mem_sectionSet (hvalid z z.2) z.2
    have hz := (hball (Metric.mem_ball.mp z.2)).2
    refine ⟨(regular_iff_of_mem hm).mpr hz.1,?_⟩
    rw [value_eq_of_mem hm]
    exact hz.2

/-- The first sufficiently large value along any unit-speed line lift is a
uniform positive distance from its initial regular germ. This derives the
first-center margin needed by the finite geometric detour construction. -/
theorem exists_initial_threshold_distance (g : SolutionGerm) (hg : Regular g) :
    ∃ r>0, ∀ (d : ℂ) (c : ℝ) (Γ : ℝ → SolutionGerm),
      ‖d‖=1 → 0≤c → ContinuousOn Γ (Icc 0 c) → Γ 0=g →
      (∀ t∈Icc 0 c, (Γ t).point=g.point+(t : ℂ)*d) →
      ‖value g‖+1≤‖value (Γ c)‖ → r≤c := by
  obtain ⟨r,hr,F,hpoint,hcenter,hbound⟩ := exists_initial_bounded_section g hg
  refine ⟨r,hr,?_⟩
  intro d c Γ hd hc hΓ h₀ hbase hhigh
  by_contra hnot
  have hcr : c<r := lt_of_not_ge hnot
  have hp : g.point+(0 : ℂ)*d∈Metric.ball g.point r := by simpa using Metric.mem_ball_self (x := g.point) hr
  have hcball : g.point+(c : ℂ)*d∈Metric.ball g.point r := by
    simpa only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,hd,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc] using hcr
  have hinit : Γ 0=F ⟨g.point+(0 : ℂ)*d,hp⟩ := by
    rw [h₀]
    simpa only [zero_mul,add_zero] using (hcenter (Metric.mem_ball_self hr)).symm
  have he := line_section_agrees F (convex_ball g.point r) hpoint hΓ hbase
    (show (0 : ℝ)∈Icc 0 c from ⟨le_rfl,hc⟩) hp hinit c ⟨hc,le_rfl⟩ hcball
  have hlow := (hbound ⟨g.point+(c : ℂ)*d,hcball⟩).2
  rw [← he] at hlow
  linarith

end WP.Analysis.PainleveGerms.SolutionGerm
