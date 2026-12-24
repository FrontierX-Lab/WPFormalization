import Papers.WP.Proof.Analysis.Painleve.ReturningSectionEnergy

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- A uniformly sized actual meromorphic disk carries the incoming threshold
germ forward by the fixed distance 3*s, even when the intervening line meets
poles. The endpoint is a genuine regular returning germ below the threshold.
This does not assert any unproved bound for the endpoint energy. -/
theorem exists_uniform_threshold_passage (B K L : ℝ)
    (hB : 0≤B) (hK : 0≤K) (hL : 0≤L) :
    ∃ s₀>0, ∀ s : ℝ, 0<s → s≤s₀ → ∀ (g : SolutionGerm) (d : ℂ),
      Regular g → ‖g.point‖≤B → ‖value g‖=(s^2)⁻¹ → ‖d‖=1 →
      ‖energyValue g‖≤K+12*L*‖value g‖ →
      ∃ Γ : ℝ → SolutionGerm,
        Γ 0=g ∧ ContinuousOn Γ (Icc 0 (3*s)) ∧
        (∀ t∈Icc 0 (3*s), (Γ t).point=g.point+(t : ℂ)*d) ∧
        Regular (Γ (3*s)) ∧ ‖value (Γ (3*s))‖<(s^2)⁻¹ := by
  obtain ⟨s₀,hs₀,h⟩ := exists_uniform_germ_disk_of_path_energy B K L hB hK hL
  refine ⟨s₀,hs₀,?_⟩
  intro s hs hsmall g d hg hp hv hd he
  obtain ⟨F,hpoint,hcenter,hcircle⟩ := h s hs hsmall g hg hp hv he
  have hdist : ∀ t : ℝ, 0≤t → dist (g.point+(t : ℂ)*d) g.point=t := by
    intro t ht
    simp only [dist_eq_norm,add_sub_cancel_left,norm_mul,hd,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hmap : MapsTo (fun t : ℝ => g.point+(t : ℂ)*d) (Icc 0 (3*s)) (Metric.ball g.point (4*s)) := by
    intro t ht
    rw [Metric.mem_ball,hdist t ht.1]
    linarith [ht.2]
  let Γ : ℝ → SolutionGerm := fun t => totalSection F g (g.point+(t : ℂ)*d)
  refine ⟨Γ,?_,sectionPath_continuousOn F g (by fun_prop) hmap,?_,?_⟩
  · dsimp [Γ]
    simp only [zero_mul,add_zero]
    rw [totalSection_eq F g (Metric.mem_ball_self (show 0<4*s by positivity))]
    exact hcenter _
  · intro t ht
    dsimp [Γ]
    rw [totalSection_eq F g (hmap ht)]
    exact hpoint _
  · have ht : 3*s∈Icc (0 : ℝ) (3*s) := ⟨by positivity,le_rfl⟩
    dsimp [Γ]
    rw [totalSection_eq F g (hmap ht)]
    exact hcircle _ (hdist (3*s) (by positivity))

end WP.Analysis.PainleveGerms.SolutionGerm
