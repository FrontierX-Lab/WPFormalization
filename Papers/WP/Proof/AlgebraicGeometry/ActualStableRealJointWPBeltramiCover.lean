import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiMotion

/-! A real analytic family of coefficients on an entire covering disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {t : X → ℂ} {G φ : ℂ → ℂ} {D : Set ℂ}

theorem cover_coefficients (hD : IsOpen D)
    (hg : ∀ z ∈ D, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (ht : AnalyticAt ℝ t x) (hx : t x = 0) :
    ∃ μ : X → Coeff, AnalyticAt ℝ μ x ∧ μ x = 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ D →
        dbar (shift G φ (t y)) z = μ y z * dz (shift G φ (t y)) z ∧
        (φ =ᶠ[𝓝 (G z)] 0 → μ y z = 0) := by
  obtain ⟨U, V, hv⟩ := local_ratios hD hg hs hc
  obtain ⟨μ, hμ, h₀, he⟩ := resolve ht hx U V
  refine ⟨μ, hμ, h₀, ?_⟩
  filter_upwards [he] with y hy
  filter_upwards [hy, hv] with z hz hUV h
  rw [(hUV h).1, (hUV h).2] at hz
  refine ⟨shift_equation (hg z h).1.differentiableAt (hg z h).2
    (hc.differentiable one_ne_zero (G z)) hz, ?_⟩
  intro hφ
  have hk : φ ∘ G =ᶠ[𝓝 z] 0 := (hg z h).1.continuousAt.eventually hφ
  simpa [dz, dbar, hk.fderiv_eq] using hz

theorem post_regular {B H : ℂ → ℂ} {z t : ℂ}
    (hg : AnalyticAt ℂ G z) (hc : ContDiff ℝ 1 φ)
    (hb : AnalyticAt ℂ B (shift G φ t z)) (he : H =ᶠ[𝓝 z] B ∘ shift G φ t) :
    ContDiffAt ℝ 1 H z ∧ (φ =ᶠ[𝓝 (G z)] 0 → DifferentiableAt ℂ H z) := by
  have hr : ContDiffAt ℝ 1 G z := hg.contDiffAt.restrict_scalars ℝ
  have hp : ContDiffAt ℝ 1 (shift G φ t) z :=
    hr.add (contDiffAt_const.mul (hc.contDiffAt.comp z hr))
  refine ⟨((hb.contDiffAt.restrict_scalars ℝ).comp z hp).congr_of_eventuallyEq he, ?_⟩
  intro hφ
  have hk : shift G φ t =ᶠ[𝓝 z] G := by
    filter_upwards [hg.continuousAt.eventually hφ] with w hw
    simp [shift, hw]
  exact hb.differentiableAt.comp z (hg.differentiableAt.congr_of_eventuallyEq hk)
    |>.congr_of_eventuallyEq he

end WP.Analysis.PlanarRegularity.Beltrami
