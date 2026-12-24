import Papers.WP.Proof.Analysis.Painleve.LineDiskCompatibility

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- A concrete common value for a family of genuine sections, using the
existing line lift away from those disks. Only points on that line or in one of
the disks are assigned any mathematical property below. -/
def lineDiskAssignment {ι : Type*} (c : ι → ℝ) (R : ℝ) (z₀ d : ℂ)
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (Γ : ℝ → SolutionGerm) (z : ℂ) : SolutionGerm := by
  classical
  exact if h : ∃ i, z∈Metric.ball (z₀+(c i : ℂ)*d) R then
    F h.choose ⟨z,h.choose_spec⟩ else Γ (((z-z₀)/d).re)

/-- The actual finite or infinite disk family is automatically compatible
when every disk section is anchored to the same existing line lift. -/
theorem lineDiskAssignment_eq_section {ι : Type*} {c : ι → ℝ} {R a b : ℝ} {z₀ d : ℂ}
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (hF : ∀ i z, (F i z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ t∈Icc a b, (Γ t).point=z₀+(t : ℂ)*d)
    (hc : ∀ i, c i∈Icc a b) (hR : 0<R)
    (hanchor : ∀ i, Γ (c i)=F i ⟨z₀+(c i : ℂ)*d,Metric.mem_ball_self hR⟩)
    (i : ι) {z : ℂ} (hz : z∈Metric.ball (z₀+(c i : ℂ)*d) R) :
    lineDiskAssignment c R z₀ d F Γ z=F i ⟨z,hz⟩ := by
  classical
  have h : ∃ j, z∈Metric.ball (z₀+(c j : ℂ)*d) R := ⟨i,hz⟩
  rw [lineDiskAssignment,dite_eq_left h]
  exact equal_radius_sections_agree (F h.choose) (F i) (hF h.choose) (hF i)
    hΓ hbase (hc h.choose) (hc i) hR (hanchor h.choose) (hanchor i)
    ⟨z,h.choose_spec,hz⟩

/-- The assignment preserves every old line germ exactly, including poles. -/
theorem lineDiskAssignment_eq_line {ι : Type*} {c : ι → ℝ} {R a b : ℝ} {z₀ d : ℂ}
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (hF : ∀ i z, (F i z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ t∈Icc a b, (Γ t).point=z₀+(t : ℂ)*d)
    (hc : ∀ i, c i∈Icc a b) (hR : 0<R) (hd : d≠0)
    (hanchor : ∀ i, Γ (c i)=F i ⟨z₀+(c i : ℂ)*d,Metric.mem_ball_self hR⟩)
    {t : ℝ} (ht : t∈Icc a b) :
    lineDiskAssignment c R z₀ d F Γ (z₀+(t : ℂ)*d)=Γ t := by
  classical
  by_cases h : ∃ i, z₀+(t : ℂ)*d∈Metric.ball (z₀+(c i : ℂ)*d) R
  · rw [lineDiskAssignment,dite_eq_left h]
    exact (line_section_agrees (F h.choose) (convex_ball _ _) (hF h.choose)
      hΓ hbase (hc h.choose) (Metric.mem_ball_self hR) (hanchor h.choose)
      t ht h.choose_spec).symm
  · rw [lineDiskAssignment,dite_eq_right h]
    simp only [add_sub_cancel_left,mul_div_cancel_right₀ _ hd,Complex.ofReal_re]

/-- On each actual disk the constructed common assignment is continuous. -/
theorem lineDiskAssignment_continuousOn_disk {ι : Type*} {c : ι → ℝ} {R a b : ℝ} {z₀ d : ℂ}
    (F : ∀ i, C(Metric.ball (z₀+(c i : ℂ)*d) R,SolutionGerm))
    (hF : ∀ i z, (F i z).point=(z : ℂ))
    {Γ : ℝ → SolutionGerm} (hΓ : ContinuousOn Γ (Icc a b))
    (hbase : ∀ t∈Icc a b, (Γ t).point=z₀+(t : ℂ)*d)
    (hc : ∀ i, c i∈Icc a b) (hR : 0<R)
    (hanchor : ∀ i, Γ (c i)=F i ⟨z₀+(c i : ℂ)*d,Metric.mem_ball_self hR⟩) (i : ι) :
    ContinuousOn (lineDiskAssignment c R z₀ d F Γ) (Metric.ball (z₀+(c i : ℂ)*d) R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (F i).continuous using 1
  funext z
  exact lineDiskAssignment_eq_section F hF hΓ hbase hc hR hanchor i z.2

end WP.Analysis.PainleveGerms.SolutionGerm
