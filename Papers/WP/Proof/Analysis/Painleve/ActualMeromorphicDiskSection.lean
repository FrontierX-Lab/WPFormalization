import Papers.WP.Proof.Analysis.Painleve.MirrorNormalDisk
import Papers.WP.Proof.Analysis.Painleve.RegularGermData

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- A canonical meromorphic actual PI function supplies valid full germs
throughout its open domain, including its genuine poles. -/
theorem valid_of_meromorphic_pi {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : MeromorphicNFOn f U)
    (hode : ∀ z∈U, AnalyticAt ℂ f z → deriv (deriv f) z=6*f z^2-6*z)
    {p : ℂ} (hp : p∈U) : Valid f p := by
  refine ⟨hf hp,?_⟩
  filter_upwards [hU.mem_nhds hp] with z hz
  exact hode z hz

/-- An actual meromorphic PI disk, identified with the incoming regular germ,
defines a continuous genuine solution-germ section over the entire disk.
Regularity is asserted explicitly on the returning inner circle. -/
theorem exists_uniform_germ_disk (B E : ℝ) (hB : 0≤B) (hE : 0≤E) :
    ∃ s₀>0, ∀ s : ℝ, 0<s → s≤s₀ → ∀ g : SolutionGerm,
      Regular g → ‖g.point‖≤B → ‖value g‖=(s^2)⁻¹ →
      ‖PainleveMirror.energy g.point (value g) (slope g)‖*s^2≤E →
      ∃ F : C(Metric.ball g.point (4*s),SolutionGerm),
        (∀ z, (F z).point=(z : ℂ)) ∧
        (∀ hp : g.point∈Metric.ball g.point (4*s), F ⟨g.point,hp⟩=g) ∧
        ∀ z : Metric.ball g.point (4*s), dist (z : ℂ) g.point=3*s →
          Regular (F z) ∧ ‖value (F z)‖<(s^2)⁻¹ := by
  obtain ⟨s₀,hs₀,hsolve⟩ := PainleveMirror.exists_normal_form_disk_of_scaled_energy B E hB hE
  refine ⟨s₀,hs₀,?_⟩
  intro s hs hsmall g hg hp hv he
  obtain ⟨f,hNF,ha,hvalue,hslope,hode,hcircle⟩ :=
    hsolve s hs hsmall g.point (value g) (slope g) hp hv he
  have hvalid : ∀ z∈Metric.ball g.point (4*s), Valid f z :=
    fun _ hz => valid_of_meromorphic_pi Metric.isOpen_ball hNF hode hz
  let F : C(Metric.ball g.point (4*s),SolutionGerm) :=
    ⟨sectionMap f _ hvalid,continuous_sectionMap f _ hvalid⟩
  refine ⟨F,(fun _ => rfl),?_,?_⟩
  · intro hz
    change ofFunction f g.point (hvalid g.point hz)=g
    rw [← finiteData_eq_ofFunction (hvalid g.point hz) ha,hvalue,hslope]
    exact finiteData_self g hg
  · intro z hz
    have hm : F z∈sectionSet f (Metric.ball g.point (4*s)) :=
      ofFunction_mem_sectionSet (hvalid z z.2) z.2
    have hc := hcircle z hz
    refine ⟨(regular_iff_of_mem hm).mpr hc.1,?_⟩
    rw [value_eq_of_mem hm]
    exact hc.2

/-- The energy bound obtained along actual earlier path pieces supplies the
uniform disk scale; no new continuation-existence premise is introduced. -/
theorem exists_uniform_germ_disk_of_path_energy (B K L : ℝ)
    (hB : 0≤B) (hK : 0≤K) (hL : 0≤L) :
    ∃ s₀>0, ∀ s : ℝ, 0<s → s≤s₀ → ∀ g : SolutionGerm,
      Regular g → ‖g.point‖≤B → ‖value g‖=(s^2)⁻¹ →
      ‖PainleveMirror.energy g.point (value g) (slope g)‖≤K+12*L*‖value g‖ →
      ∃ F : C(Metric.ball g.point (4*s),SolutionGerm),
        (∀ z, (F z).point=(z : ℂ)) ∧
        (∀ hp : g.point∈Metric.ball g.point (4*s), F ⟨g.point,hp⟩=g) ∧
        ∀ z : Metric.ball g.point (4*s), dist (z : ℂ) g.point=3*s →
          Regular (F z) ∧ ‖value (F z)‖<(s^2)⁻¹ := by
  obtain ⟨s₁,hs₁,h⟩ := exists_uniform_germ_disk B (K+12*L) hB (by positivity)
  refine ⟨min s₁ 1,lt_min hs₁ (by norm_num),?_⟩
  intro s hs hsmall g hg hp hv he
  exact h s hs (hsmall.trans (min_le_left _ _)) g hg hp hv
    (PainleveMirror.scaled_energy_of_path_bound hs (hsmall.trans (min_le_right _ _)) hK hv he)

end WP.Analysis.PainleveGerms.SolutionGerm
