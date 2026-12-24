import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualWeak
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDiskDifference

/-! Analytic variation of scaled differences without regularity of the normalization. -/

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

theorem residual_family (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    AnalyticAt ℝ (front ∘ H) x ∧ AnalyticAt ℝ (back ∘ H) x ∧
    (∀ᶠ y in 𝓝 x, (front (H y) =ᵐ[volume] dz (residual (H y))) ∧
      (back (H y) =ᵐ[volume] dbar (residual (H y)))) := by
  have hn : ∀ᶠ y in 𝓝 x, ‖μ y‖ < 1 / 2 :=
    hμ.continuousAt.norm.eventually (gt_mem_nhds (by norm_num [h₀]))
  have hw := (hn.and h).mono (fun _ hy => residual_weak hr hy.1 hy.2)
  have ht := normalized (p := front ∘ H) (q := back ∘ H) (reflect_analytic hμ)
    (by simp [h₀]) (isCompact_closedBall 0 (1 + r⁻¹))
    (hs.mono fun _ hy => reflect_support hr hy) (hw.mono fun _ hy => hy.2.1)
    (hw.mono fun _ hy => hy.2.2)
  exact ⟨ht.1, ht.2, hw.mono fun _ hy => hy.1⟩

omit [NormedSpace ℝ E] in
theorem residual_germ {a : ℂ} (ha : ‖a‖ < 1)
    (hg : ∀ᶠ v : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (H v.1) v.2) :
    ∀ᶠ v : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (residual (H v.1)) v.2 := by
  filter_upwards [hg, continuousAt_snd.norm.eventually (gt_mem_nhds ha)] with v hv hk
  have ht := hv.congr_of_eventuallyEq (double_in hk)
  exact (ht.const_mul _).sub differentiableAt_id

theorem scaled_difference (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hga : ∀ᶠ v : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (H v.1) v.2)
    (hgb : ∀ᶠ v : E × ℂ in 𝓝 (x, b), DifferentiableAt ℂ (H v.1) v.2) :
    AnalyticAt ℝ (fun y => scale (H y) * (H y b - H y a)) x := by
  obtain ⟨hp, hq, hd⟩ := residual_family hμ h₀ hr hs h
  have ht : ∀ᶠ y in 𝓝 x, ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (residual (H y)) z := by
    filter_upwards [h] with y hy
    obtain ⟨_, hy', hc, _, _, u, hu⟩ := hy
    exact fun z hz => residual_smooth hu hy' hc z (mem_ball_zero_iff.mp hz).ne
  have hh := disk_difference (f := residual ∘ H) hp hq hd ht ha hb
    (residual_germ ha hga) (residual_germ hb hgb)
  apply (hh.add (analyticAt_const (v := b - a))).congr
  filter_upwards with y
  simp only [Pi.add_apply, Function.comp_apply, residual, double, ite_eq_left ha, ite_eq_left hb]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
