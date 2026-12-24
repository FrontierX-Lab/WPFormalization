import Papers.WP.Proof.HigherOrder.AllOrderCriticalAnchor
import Papers.WP.Proof.HigherOrder.MarkedRelativeGevrey

/-! The actual endpoint limit for each fixed stable genus and marking count,
from the homogeneous critical comparison. No all-order expansion is needed. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter
open scoped Topology

theorem exact_endpoint_limit_component (P : PsiTheory) (g p : ℕ) (hg : 2 ≤ g) (hp : 1 ≤ p) :
    Tendsto (fun Y => Real.pi * markedF P g p (XR Y) / markedModel g p Y)
      (𝓝[<] y₀) (𝓝 (exactEndpoint P g p)) := by
  have hs : Stable g p := by unfold Stable; omega
  have hh : 1 ≤ complexity g p := by unfold complexity; omega
  have hE : 0 < exactEndpoint P g p := by
    rw [exactEndpoint_eq_normalizedMarkedModel]
    have hW := W_pos P g p hp hs y₀ ⟨y₀_pos.le, le_rfl⟩
    rw [W] at hW
    have hU : 0 < normalized P g (List.replicate p 0) y₀ :=
      (mul_pos_iff_of_pos_left (pow_pos (by norm_num : (0 : ℝ) < 4) g)).mp hW
    exact div_pos (mul_pos Real.pi_pos hU) (normalizedMarkedModel_pos g p hs y₀ ⟨y₀_pos.le, le_rfl⟩)
  obtain ⟨C, δ, _hC, hδ, hbound⟩ := prefactor_log_critical_uniform_anchor
  have hid : Tendsto (fun Y : ℝ => Y) (𝓝[<] y₀) (𝓝 y₀) :=
    (continuousAt_id : ContinuousAt (fun Y : ℝ => Y) y₀).tendsto.mono_left nhdsWithin_le_nhds
  have hgap : Tendsto (fun Y : ℝ => y₀-Y) (𝓝[<] y₀) (𝓝 0) := by
    simpa only [sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => y₀) (𝓝[<] y₀) (𝓝 y₀)).sub hid)
  have hb : ∀ᶠ Y : ℝ in 𝓝[<] y₀,
      ‖prefactorLogError P g p Y-Real.log (exactEndpoint P g p)‖ ≤
        C * (complexity g p : ℝ) * (y₀-Y) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds,
      hgap.eventually (eventually_lt_nhds hδ)] with Y hY hY0 hsmall
    simpa only [Real.norm_eq_abs] using hbound P g p hp hs hh Y ⟨hY0.le, hY⟩ hsmall.le
  have hdiff : Tendsto (fun Y => prefactorLogError P g p Y-Real.log (exactEndpoint P g p))
      (𝓝[<] y₀) (𝓝 0) := by
    apply squeeze_zero_norm' hb
    simpa only [mul_zero] using (tendsto_const_nhds.mul hgap :
      Tendsto (fun Y => (C * (complexity g p : ℝ)) * (y₀-Y)) (𝓝[<] y₀)
        (𝓝 ((C * (complexity g p : ℝ))*0)))
  have hlog : Tendsto (prefactorLogError P g p) (𝓝[<] y₀)
      (𝓝 (Real.log (exactEndpoint P g p))) := by
    simpa only [zero_add, sub_add_cancel] using hdiff.add_const (Real.log (exactEndpoint P g p))
  have he := Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_log hE] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds y₀_pos).filter_mono nhdsWithin_le_nhds] with Y hY hY0
  exact exp_prefactorLogError P g p hp hs Y ⟨hY0.le, hY⟩

end WP.HigherOrder.V5
