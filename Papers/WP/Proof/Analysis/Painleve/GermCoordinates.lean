import Papers.WP.Proof.Analysis.Painleve.PainleveGermTopology

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- An actual valid representative of a genuine PI germ. -/
def representative (g : SolutionGerm) : ℂ → ℂ := g.validRepresentative.choose

theorem representative_valid (g : SolutionGerm) : Valid (representative g) g.point :=
  g.validRepresentative.choose_spec.1

theorem representative_germ (g : SolutionGerm) :
    (representative g : Filter.Germ (𝓝 g.point) ℂ)=g.functionGerm :=
  g.validRepresentative.choose_spec.2

/-- The canonical value of the actual function germ, zero by convention at poles. -/
def value (g : SolutionGerm) : ℂ := g.functionGerm.value

/-- The ordinary derivative value of a representative, invariant under equality
of full function germs. It is used only at regular points below. -/
def slope (g : SolutionGerm) : ℂ := deriv (representative g) g.point

/-- The regular locus consists of actual analytic germs, not poles with assigned
finite values. -/
def Regular (g : SolutionGerm) : Prop := AnalyticAt ℂ (representative g) g.point

theorem representative_eq_germ_of_mem {g : SolutionGerm} {f : ℂ → ℂ} {U : Set ℂ}
    (hg : g ∈ sectionSet f U) : representative g =ᶠ[𝓝 g.point] f :=
  Filter.Germ.coe_eq.mp ((representative_germ g).trans hg.2)

theorem value_eq_of_mem {g : SolutionGerm} {f : ℂ → ℂ} {U : Set ℂ}
    (hg : g ∈ sectionSet f U) : value g=f g.point := by
  unfold value
  rw [hg.2]
  rfl

theorem slope_eq_of_mem {g : SolutionGerm} {f : ℂ → ℂ} {U : Set ℂ}
    (hg : g ∈ sectionSet f U) : slope g=deriv f g.point :=
  (representative_eq_germ_of_mem hg).deriv_eq

theorem regular_iff_of_mem {g : SolutionGerm} {f : ℂ → ℂ} {U : Set ℂ}
    (hg : g ∈ sectionSet f U) : Regular g ↔ AnalyticAt ℂ f g.point :=
  analyticAt_congr (representative_eq_germ_of_mem hg)

/-- A continuous path in the actual continuation space has genuine function
representatives locally in its parameter. No representation data is assumed. -/
theorem continuousAt_eventually_section {A : Type*} [TopologicalSpace A]
    {Γ : A → SolutionGerm} {a : A} (hΓ : ContinuousAt Γ a) :
    ∃ (f : ℂ → ℂ) (r : ℝ), 0<r ∧
      (∀ z ∈ Metric.ball (Γ a).point r, Valid f z) ∧
      ∀ᶠ b in 𝓝 a, Γ b ∈ sectionSet f (Metric.ball (Γ a).point r) := by
  obtain ⟨f,r,hr,hf,hg⟩ := exists_section_ball (Γ a)
  exact ⟨f,r,hr,hf,hΓ.eventually ((isOpen_sectionSet f Metric.isOpen_ball hf).mem_nhds hg)⟩

/-- The representative extraction also works for one-sided parameter domains,
which are required at endpoints of actual continuation segments. -/
theorem continuousWithinAt_eventually_section {A : Type*} [TopologicalSpace A]
    {Γ : A → SolutionGerm} {S : Set A} {a : A} (hΓ : ContinuousWithinAt Γ S a) :
    ∃ (f : ℂ → ℂ) (r : ℝ), 0<r ∧
      (∀ z ∈ Metric.ball (Γ a).point r, Valid f z) ∧
      Γ a ∈ sectionSet f (Metric.ball (Γ a).point r) ∧
      ∀ᶠ b in 𝓝[S] a, Γ b ∈ sectionSet f (Metric.ball (Γ a).point r) := by
  obtain ⟨f,r,hr,hf,hg⟩ := exists_section_ball (Γ a)
  exact ⟨f,r,hr,hf,hg,hΓ.eventually ((isOpen_sectionSet f Metric.isOpen_ball hf).mem_nhds hg)⟩

end WP.Analysis.PainleveGerms.SolutionGerm
