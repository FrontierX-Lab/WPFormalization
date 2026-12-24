import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPatchFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiCentre

/-! The centered square for a pair of disjoint marked motions is smooth on the base. -/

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

theorem patch_density (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (hz : φ =ᶠ[𝓝 (G 0)] 0) (ht : AnalyticAt ℝ t x) (hx : t x = 0)
    (hs' : HasCompactSupport ψ) (hc' : ContDiff ℝ 1 ψ)
    (hz' : ψ =ᶠ[𝓝 (G 0)] 0) (hu : AnalyticAt ℝ u x) (hx' : u x = 0)
    (hsep : ∀ w, φ =ᶠ[𝓝 w] 0 ∨ ψ =ᶠ[𝓝 w] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G (patches φ ψ (t y) (u y)) 1 (H y)) :
    ContDiffAt ℝ ∞ (fun y => ‖deriv (H y) 0‖ ^ 2) x ∧
      ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ AnalyticAt ℂ (H y) 0 ∧ deriv (H y) 0 ≠ 0 := by
  obtain ⟨μ, r, hm, h₀, hr, hk, hh⟩ :=
    patch_family hg hs hc hz ht hx hs' hc' hz' hu hx' hsep hH
  constructor
  · refine centre_square (H := H) hr ?_ ?_
    · filter_upwards [hh] with y hy using ⟨hy.2.1, hy.2.2.2.2.1, hy.2.2.2.1⟩
    filter_upwards [(phase_smooth hm h₀ hr hk hh).eventually (by simp)] with v hv
    exact hv.of_le (by simp)
  filter_upwards [hh] with y hy
  have h : DifferentiableOn ℂ (H y) (ball 0 r) :=
    fun z h => (hy.2.2.2.1 z h).differentiableWithinAt
  exact ⟨hy.2.1, h.analyticOnNhd isOpen_ball _ (mem_ball_self hr), hy.2.2.2.2.1⟩

end WP.Analysis.PlanarRegularity.Beltrami
