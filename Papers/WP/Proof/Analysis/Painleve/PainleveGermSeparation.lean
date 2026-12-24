import Papers.WP.Proof.Analysis.Painleve.PainleveGermTopology
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter Topology
open scoped Topology

/-- Distinct actual PI germs over the same base point have disjoint open
representative neighborhoods. This follows from the proved canonical meromorphic
identity principle, not from an assumed separated-space interface. -/
theorem point_isSeparatedMap : IsSeparatedMap point := by
  intro g₁ g₂ hpoint hne
  obtain ⟨f,r,hr,hf,hg₁⟩ := exists_section_ball g₁
  obtain ⟨k,t,ht,hk,hg₂⟩ := exists_section_ball g₂
  let D := Metric.ball g₁.point (min r t)
  have hD : IsOpen D := Metric.isOpen_ball
  have hp₁ : g₁.point ∈ D := Metric.mem_ball_self (lt_min hr ht)
  have hp₂ : g₂.point ∈ D := by simpa only [hpoint] using hp₁
  have hDf : ∀ z ∈ D, Valid f z := fun z hz => hf z
    (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left r t))
  have hDk : ∀ z ∈ D, Valid k z := by
    intro z hz
    apply hk z
    rw [Metric.mem_ball, ← hpoint]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right r t)
  have hg₁D : g₁ ∈ sectionSet f D := ⟨hp₁,hg₁.2⟩
  have hg₂D : g₂ ∈ sectionSet k D := ⟨hp₂,hg₂.2⟩
  refine ⟨sectionSet f D, sectionSet k D, isOpen_sectionSet f hD hDf,
    isOpen_sectionSet k hD hDk, hg₁D,hg₂D,?_⟩
  rw [Set.disjoint_left]
  intro h hhf hhk
  have he : f =ᶠ[𝓝 h.point] k := Filter.Germ.coe_eq.mp (hhf.2.symm.trans hhk.2)
  have heq : EqOn f k D := MeromorphicContinuation.eqOn_of_germ
    (fun _ hz => (hDf _ hz).1) (fun _ hz => (hDk _ hz).1)
    (convex_ball _ _).isPreconnected hhf.1 he
  have he₂ : f =ᶠ[𝓝 g₂.point] k := Filter.eventually_of_mem (hD.mem_nhds hp₂) heq
  have hg₂f : g₂ ∈ sectionSet f D :=
    ⟨hp₂,hg₂D.2.trans (Filter.Germ.coe_eq.mpr he₂).symm⟩
  exact hne (point_injOn_sectionSet f D hg₁D hg₂f hpoint)

end WP.Analysis.PainleveGerms.SolutionGerm
