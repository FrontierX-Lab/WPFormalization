import Papers.WP.Proof.Analysis.Painleve.GermCoordinates
import Papers.WP.Proof.Analysis.Painleve.DiskSectionPaths

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- Every actual meromorphic PI germ, including a pole germ, has a genuine
section whose punctured disk is regular. The original center germ is retained
without assuming regularity there. -/
theorem exists_punctured_regular_section (g : SolutionGerm) :
    ∃ r>0, ∃ F : C(Metric.ball g.point r,SolutionGerm),
      (∀ z, (F z).point=(z : ℂ)) ∧
      (∀ hp : g.point∈Metric.ball g.point r, F ⟨g.point,hp⟩=g) ∧
      ∀ z : Metric.ball g.point r, (z : ℂ)≠g.point → Regular (F z) := by
  obtain ⟨f,r,hr,hvalid,hg⟩ := exists_section_ball g
  have hvalid₀ := hvalid g.point (Metric.mem_ball_self hr)
  have hpunct := hvalid₀.1.meromorphicAt.eventually_analyticAt
  rw [eventually_nhdsWithin_iff] at hpunct
  obtain ⟨ρ,hρ,hρf⟩ := Metric.eventually_nhds_iff.mp hpunct
  have hR : 0<min r ρ := lt_min hr hρ
  have hvalid' : ∀ z∈Metric.ball g.point (min r ρ), Valid f z := by
    intro z hz
    exact hvalid z (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)))
  let F : C(Metric.ball g.point (min r ρ),SolutionGerm) :=
    ⟨sectionMap f _ hvalid',continuous_sectionMap f _ hvalid'⟩
  refine ⟨min r ρ,hR,F,(fun _ => rfl),?_,?_⟩
  · intro hp
    apply point_injOn_sectionSet f (Metric.ball g.point (min r ρ))
      (ofFunction_mem_sectionSet (hvalid' g.point hp) hp) ⟨hp,hg.2⟩
    rfl
  · intro z hz
    have ha : AnalyticAt ℂ f z := hρf
      ((Metric.mem_ball.mp z.2).trans_le (min_le_right _ _)) hz
    exact (regular_iff_of_mem (ofFunction_mem_sectionSet (hvalid' z z.2) z.2)).mpr ha

end WP.Analysis.PainleveGerms.SolutionGerm
