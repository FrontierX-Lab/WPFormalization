import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTranslateGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualFamily

/-! Reconstruction at each holomorphic interior point of a moving disk. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

theorem scaled_at (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r)
    {w : ℂ} (hw : ‖w‖ < 1)
    (hh : ∀ᶠ v : E × ℂ in 𝓝 (x, w), DifferentiableAt ℂ (H v.1) v.2) :
    ContDiffAt ℝ ω (fun v : E × ℂ => scale (H v.1) * H v.1 v.2) (x, w) := by
  obtain ⟨hp, hq, hd⟩ := residual_family hμ h₀ hr hs h
  have hk : ∀ᶠ v : E × ℂ in 𝓝 (x, w), ‖v.2‖ < 1 :=
    continuousAt_snd.norm.eventually (gt_mem_nhds hw)
  have ht := translated_germ (w := w) (f := residual ∘ H) hp hq hd
    (by
      filter_upwards [residual_germ hw hh, continuousAt_fst.eventually h, hk] with v hv h₁ h₂
      obtain ⟨_, hz, hc, _, _, u, hu⟩ := h₁
      exact ⟨hv, residual_smooth hu hz hc v.2 (ne_of_lt h₂)⟩)
  have hl := scaled_difference hμ h₀ hr hs h (by simp : ‖(0 : ℂ)‖ < 1) hw
    (by
      filter_upwards [continuousAt_fst.eventually h,
        continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) hr)] with v hv hz
      exact hv.2.2.2.1 _ hz) hh
  let A : E × ℂ → E × ℂ := fun v => (v.1, v.2 - w)
  have hc : ContDiffAt ℝ ω A (x, w) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)
  have ha : ContDiffAt ℝ ω (fun v : E × ℂ => residual (H v.1) (w + v.2) -
      residual (H v.1) w) (A (x, w)) := by simpa [A] using ht
  apply (((ha.comp _ hc).add (hl.contDiffAt.comp (x, w) (f := Prod.fst) contDiffAt_fst)).add
    (contDiffAt_snd.sub (contDiffAt_const (c := w)))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually h, hk] with v hv hw'
  change ‖v.2‖ < 1 at hw'
  simp only [Function.comp_apply, A, add_sub_cancel, residual, double, ite_eq_left hw,
    ite_eq_left hw', hv.2.1]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
