import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiScaleSmooth

/-! A unit phase makes the disk uniformization jointly smooth near the centre. -/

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

def phase (F : ℂ → ℂ) : ℂ := (↑‖scale F‖ : ℂ)⁻¹ * scale F

theorem phase_unit {F : ℂ → ℂ} {ν : Coeff} (h : diskSolution F ν r) : ‖phase F‖ = 1 := by
  rw [phase, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (scale_ne h))

theorem phase_smooth (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r) :
    ContDiffAt ℝ ω (fun v : E × ℂ => phase (H v.1) * H v.1 v.2) (x, 0) := by
  have hk := scale_smooth hμ h₀ hr hs h
  have hc : ContDiffAt ℝ ω (fun v : E × ℂ => (↑‖scale (H v.1)‖ : ℂ)) (x, 0) :=
    ofRealCLM.contDiff.contDiffAt.comp _ (hk.comp (x, (0 : ℂ)) (f := Prod.fst) contDiffAt_fst)
  have hn : (↑‖scale (H x)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (scale_ne h.self_of_nhds))
  apply ((hc.inv hn).mul (scaled_germ hμ h₀ hr hs h)).congr_of_eventuallyEq
  exact Eventually.of_forall fun v => mul_assoc _ _ _

theorem smooth_disk (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x,
      (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
      H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
      (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧
      deriv (H y) 0 ≠ 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z.val = (u z).val)) :
    ∃ s : E → ℂ, (∀ᶠ y in 𝓝 x, ‖s y‖ = 1) ∧
      (∀ᶠ v in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ∞ (fun v : E × ℂ => s v.1 * H v.1 v.2) v) := by
  refine ⟨phase ∘ H, h.mono fun _ hy => phase_unit hy, ?_⟩
  filter_upwards [(phase_smooth hμ h₀ hr hs h).eventually (by simp)] with v hv
  exact hv.of_le (by simp)

end WP.Analysis.PlanarRegularity.Beltrami
