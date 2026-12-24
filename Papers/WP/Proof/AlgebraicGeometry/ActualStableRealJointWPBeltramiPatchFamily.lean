import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTwo

/-! Real analytic disk coefficients for two independent marked motions. -/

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

theorem patch_family (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (hz : φ =ᶠ[𝓝 (G 0)] 0) (ht : AnalyticAt ℝ t x) (hx : t x = 0)
    (hs' : HasCompactSupport ψ) (hc' : ContDiff ℝ 1 ψ)
    (hz' : ψ =ᶠ[𝓝 (G 0)] 0) (hu : AnalyticAt ℝ u x) (hx' : u x = 0)
    (hsep : ∀ w, φ =ᶠ[𝓝 w] 0 ∨ ψ =ᶠ[𝓝 w] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G (patches φ ψ (t y) (u y)) 1 (H y)) :
    ∃ (μ : X → Coeff) (r : ℝ), AnalyticAt ℝ μ x ∧ μ x = 0 ∧ 0 < r ∧
      (∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
        H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
        (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧ deriv (H y) 0 ≠ 0 ∧
        ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z = (u z).val := by
  obtain ⟨μ, hμ, h₀, he⟩ := cover_coefficients isOpen_ball hg hs hc ht hx
  obtain ⟨ν, hν, h₁, he'⟩ := cover_coefficients isOpen_ball hg hs' hc' hu hx'
  have ho : (0 : ℂ) ∈ 𝔻₀ := mem_ball_self one_pos
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp
    ((vanishing_near ho (hg 0 ho).1 hz).and (vanishing_near ho (hg 0 ho).1 hz'))
  have hf (z) (h : z ∈ ball (0 : ℂ) r) := hd (show dist z 0 < r from h)
  refine ⟨fun y => μ y + ν y, r, hμ.add hν, by simp [h₀, h₁], hr, ?_, ?_⟩
  · filter_upwards [he, he'] with y hy hy'
    filter_upwards [hy, hy', Lp.coeFn_add (μ y) (ν y)] with z h h' ha hh
    obtain ⟨⟨hz, hφ⟩, _, hψ⟩ := hf z hh
    rw [ha, Pi.add_apply, (h hz).2 hφ, (h' hz).2 hψ, add_zero]
  filter_upwards [hH, he, he'] with y hy hy' hy''
  have hh (z) (h : z ∈ 𝔻₀) := lifted hy (hg z h).1 (patch_smooth hc hc' _ _) h
  have ha (z) (h : z ∈ ball (0 : ℂ) r) :=
    (hh z (hf z h).1.1).2.1 (patch_off (hf z h).1.2 (hf z h).2.2 _ _)
  refine ⟨?_, hy.1, fun z h => (hh z h).1, ha,
    lifted_deriv hy hr (fun {z} h => (hf z h).1.1) ha, hy.2.1⟩
  filter_upwards [hy', hy'', Lp.coeFn_add (μ y) (ν y)] with z h h' hk hz
  rw [hk, Pi.add_apply]
  exact (hh z hz).2.2 _ (patch_equation (hg z hz).1.continuousAt (hsep _) (h hz) (h' hz))

end WP.Analysis.PlanarRegularity.Beltrami
