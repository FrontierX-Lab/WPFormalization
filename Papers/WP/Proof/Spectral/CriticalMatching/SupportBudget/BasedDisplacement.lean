import Papers.WP.Proof.Spectral.Funnel.PingPong.EffectiveParabolicRepresentation
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SupportBudget
open Set Metric
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- A uniform ACTUAL based displacement for the original concrete family.
The ping-pong input is the complex norm of g•I itself, not a group/matrix
norm near identity, so compact rotation isotropy is not being ignored. -/
theorem uniform_source_based_displacement (a : ℝ) (ha : 2<a) :
    ∃ c : ℝ,0<c ∧ ∀ w : ℝ,a≤w → ∀ γ : (sourceHom w).range,
      γ≠1 → c≤dist UpperHalfPlane.I (γ • UpperHalfPlane.I) := by
  let O : Set ℍ := {z | (a-1)⁻¹<‖(z:ℂ)‖ ∧ ‖(z:ℂ)‖<a-1}
  have hn : Continuous (fun z : ℍ => ‖(z:ℂ)‖) := UpperHalfPlane.continuous_coe.norm
  have hOo : IsOpen O := (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
  have hIa : (a-1)⁻¹<1 := (inv_lt_one₀ (by linarith : 0<a-1)).mpr (by linarith)
  have hIO : UpperHalfPlane.I∈O := by
    change (a-1)⁻¹<‖((UpperHalfPlane.I:ℍ):ℂ)‖ ∧ ‖((UpperHalfPlane.I:ℍ):ℂ)‖<a-1
    simpa only [UpperHalfPlane.coe_I,Complex.norm_I] using And.intro hIa (show 1<a-1 by linarith)
  obtain ⟨c,hc,hcO⟩ := Metric.mem_nhds_iff.mp (hOo.mem_nhds hIO)
  refine ⟨c,hc,?_⟩
  intro w hw γ hγ
  obtain ⟨x,hxγ⟩ := γ.property
  have hx : x≠1 := by
    intro hx
    apply hγ
    apply Subtype.ext
    rw [←hxγ,hx,map_one]
    rfl
  have hgap := sourcePSLHom_norm_gap w (ha.trans_le hw) x hx
  rw [sourcePSLHom_smul,hxγ] at hgap
  by_contra hdist
  have hmem : γ • UpperHalfPlane.I∈O := hcO (by
    simpa only [mem_ball,dist_comm] using lt_of_not_ge hdist)
  rcases hgap with hlarge | hsmall
  · have hh : a-1≤‖((γ • UpperHalfPlane.I:ℍ):ℂ)‖ := (sub_le_sub_right hw 1).trans hlarge
    exact not_lt_of_ge hh hmem.2
  · have hinv : (w-1)⁻¹≤(a-1)⁻¹ := inv_anti₀ (by linarith : 0<a-1) (sub_le_sub_right hw 1)
    exact not_lt_of_ge (hsmall.trans hinv) hmem.1

end WP.V5.Stage1.SupportBudget
