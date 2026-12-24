import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiScaleRatio

/-! Real-analytic variation of the squared size of the normalization. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem scale_square (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    AnalyticAt ℝ (fun y => ‖scale (H y)‖ ^ 2) x := by
  have ha : 1 + r⁻¹ < ‖anchor r + 1‖ := by
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [anchor, add_re, ofReal_re, one_re]
    linarith
  have hb : 1 + r⁻¹ < ‖anchor r‖ := by
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [anchor, ofReal_re]
    linarith
  have hu := (reciprocal_analytic hμ h₀ hr hs h ha).sub (reciprocal_analytic hμ h₀ hr hs h hb)
  have ha' : 1 < ‖anchor r + 1‖ := by linarith [inv_pos.mpr hr]
  have hb' : 1 < ‖anchor r‖ := by linarith [inv_pos.mpr hr]
  have hn (y : E) (hy : diskSolution (H y) (μ y) r) :=
    sub_ne_zero.mpr (reciprocal_ne hy ha' hb' (by simp))
  have ht := (outer_difference hμ h₀ hr hs h).div hu (hn x h.self_of_nhds)
  apply ((reCLM.analyticAt _).comp ht).congr
  filter_upwards [h] with y hy
  change ((scale (H y) * (double (H y) (anchor r + 1) - double (H y) (anchor r))) /
    (reciprocal (H y) (anchor r + 1) - reciprocal (H y) (anchor r))).re = _
  rw [mul_sub, reciprocal_eq hy ha', reciprocal_eq hy hb', ← mul_sub,
    mul_div_cancel_right₀ _ (hn y hy), ofReal_re]

theorem scale_smooth (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    ContDiffAt ℝ ω (fun y => ‖scale (H y)‖) x := by
  have hn := norm_pos_iff.mpr (scale_ne h.self_of_nhds)
  have hk : ContDiffAt ℝ ω (fun y => ‖scale (H y)‖ ^ 2) x :=
    (scale_square hμ h₀ hr hs h).contDiffAt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hk.sqrt (sq_pos_of_pos hn).ne'

end WP.Analysis.PlanarRegularity.Beltrami
