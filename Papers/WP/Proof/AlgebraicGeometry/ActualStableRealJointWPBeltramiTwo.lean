import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftFamily

/-! Local equations for disjoint motions of two punctures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t : X → ℂ} {G φ : ℂ → ℂ} {H : X → ℂ → ℂ}

variable {ψ : ℂ → ℂ} {u : X → ℂ}


def patches (φ ψ : ℂ → ℂ) (a b : ℂ) : ℂ → ℂ :=
  fun w => a * φ w + b * ψ w

theorem patch_smooth (hc : ContDiff ℝ 1 φ) (hd : ContDiff ℝ 1 ψ) (a b : ℂ) :
    ContDiff ℝ 1 (patches φ ψ a b) :=
  (contDiff_const.mul hc).add (contDiff_const.mul hd)

theorem patch_off {w : ℂ} (h : φ =ᶠ[𝓝 w] 0) (k : ψ =ᶠ[𝓝 w] 0) (a b : ℂ) :
    patches φ ψ a b =ᶠ[𝓝 w] 0 := by
  filter_upwards [h, k] with v hv hv' using by simp [patches, hv, hv']

theorem patch_equation {z a b m n : ℂ} (hg : ContinuousAt G z)
    (h : φ =ᶠ[𝓝 (G z)] 0 ∨ ψ =ᶠ[𝓝 (G z)] 0)
    (h₁ : dbar (shift G φ a) z = m * dz (shift G φ a) z ∧ (φ =ᶠ[𝓝 (G z)] 0 → m = 0))
    (h₂ : dbar (shift G ψ b) z = n * dz (shift G ψ b) z ∧ (ψ =ᶠ[𝓝 (G z)] 0 → n = 0)) :
    dbar (shift G (patches φ ψ a b) 1) z = (m + n) * dz (shift G (patches φ ψ a b) 1) z := by
  rcases h with h|h
  · have he : shift G (patches φ ψ a b) 1 =ᶠ[𝓝 z] shift G ψ b := by
      filter_upwards [hg.eventually h] with w hw using by simp [shift, patches, hw]
    simpa only [dbar, dz, he.fderiv_eq, h₁.2 h, zero_add] using h₂.1
  have he : shift G (patches φ ψ a b) 1 =ᶠ[𝓝 z] shift G φ a := by
    filter_upwards [hg.eventually h] with w hw using by simp [shift, patches, hw]
  simpa only [dbar, dz, he.fderiv_eq, h₂.2 h, add_zero] using h₁.1

end WP.Analysis.PlanarRegularity.Beltrami
