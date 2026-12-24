import Papers.WP.Proof.Analysis.Painleve.DiskSectionPaths

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- The actual mirror construction produces a whole continuous germ section
anchored at the incoming germ, regular on the entire inner circle. Every actual
circle path in that same section satisfies the original PI energy bound.
The exterior default carries no regularity, ODE, or continuation claim. -/
theorem exists_uniform_returning_section_with_energy (B K L : ℝ)
    (hB : 0≤B) (hK : 0≤K) (hL : 0≤L) :
    ∃ s₀>0, ∀ s : ℝ, 0<s → s≤s₀ → ∀ g : SolutionGerm,
      Regular g → ‖g.point‖≤B → ‖value g‖=(s^2)⁻¹ →
      ‖energyValue g‖≤K+12*L*‖value g‖ →
      ∃ Ψ : ℂ → SolutionGerm,
        ContinuousOn Ψ (Metric.ball g.point (4*s)) ∧ Ψ g.point=g ∧
        (∀ z∈Metric.ball g.point (4*s), (Ψ z).point=z) ∧
        (∀ z : ℂ, dist z g.point=3*s → Regular (Ψ z) ∧ ‖value (Ψ z)‖<(s^2)⁻¹) ∧
        ∀ (γ d : ℝ → ℂ) (D : ℝ),
          (∀ t∈Icc (0 : ℝ) 1, HasDerivWithinAt γ (d t) (Icc 0 1) t) →
          (∀ t∈Icc (0 : ℝ) 1, dist (γ t) g.point=3*s) →
          (∀ t∈Icc (0 : ℝ) 1, ‖d t‖≤D) →
          ‖energyValue (Ψ (γ 1))-energyValue (Ψ (γ 0))‖≤12*(s^2)⁻¹*D := by
  obtain ⟨s₀,hs₀,h⟩ := exists_uniform_germ_disk_of_path_energy B K L hB hK hL
  refine ⟨s₀,hs₀,?_⟩
  intro s hs hsmall g hg hp hv he
  obtain ⟨F,hpoint,hcenter,hcircle⟩ := h s hs hsmall g hg hp hv he
  have hself : g.point∈Metric.ball g.point (4*s) := Metric.mem_ball_self (by positivity)
  refine ⟨totalSection F g,totalSection_continuousOn F g,?_,?_,?_,?_⟩
  · rw [totalSection_eq F g hself]
    exact hcenter hself
  · intro z hz
    rw [totalSection_eq F g hz]
    exact hpoint _
  · intro z hz
    have hzball : z∈Metric.ball g.point (4*s) := by
      simp only [Metric.mem_ball,hz]
      linarith
    rw [totalSection_eq F g hzball]
    exact hcircle _ hz
  · intro γ d D hγ hc hsD
    have hE := circle_section_energy_bound hs F g hpoint
      (fun z hz => ⟨(hcircle z hz).1,(hcircle z hz).2.le⟩)
      (convex_Icc (0 : ℝ) 1) hγ hc hsD
      (show (0 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
      (show (1 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
    simpa using hE

end WP.Analysis.PainleveGerms.SolutionGerm
