import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftData

/-! Uniform conformal neighborhoods of the center and of all sample points. -/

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

theorem vanishing_near {w : ℂ} (hw : w ∈ 𝔻₀) (hg : AnalyticAt ℂ G w)
    (hz : φ =ᶠ[𝓝 (G w)] 0) : ∀ᶠ z in 𝓝 w, z ∈ 𝔻₀ ∧ φ =ᶠ[𝓝 (G z)] 0 :=
  (isOpen_ball.eventually_mem hw).and (hg.continuousAt.eventually hz.eventually_nhds)

omit [NormedSpace ℝ X] in
theorem holomorphic_near {w : ℂ} (hw : w ∈ 𝔻₀)
    (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hc : ContDiff ℝ 1 φ) (hz : φ =ᶠ[𝓝 (G w)] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G φ (t y) (H y)) :
    ∀ᶠ v : X × ℂ in 𝓝 (x, w), DifferentiableAt ℂ (H v.1) v.2 := by
  filter_upwards [continuousAt_fst.eventually hH,
    continuousAt_snd.eventually (vanishing_near hw (hg w hw).1 hz)] with v hy hv
  exact (lifted hy (hg _ hv.1).1 hc hv.1).2.1 hv.2

theorem lift_family (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (hz : φ =ᶠ[𝓝 (G 0)] 0) (ht : AnalyticAt ℝ t x) (hx : t x = 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G φ (t y) (H y)) :
    ∃ (μ : X → Coeff) (r : ℝ), AnalyticAt ℝ μ x ∧ μ x = 0 ∧ 0 < r ∧
      (∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
        H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
        (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧ deriv (H y) 0 ≠ 0 ∧
        ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z = (u z).val := by
  obtain ⟨μ, hμ, h₀, he⟩ := cover_coefficients isOpen_ball hg hs hc ht hx
  have ho : (0 : ℂ) ∈ 𝔻₀ := mem_ball_self one_pos
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp (vanishing_near ho (hg 0 ho).1 hz)
  have hf (z) (h : z ∈ ball (0 : ℂ) r) := hd (show dist z 0 < r from h)
  refine ⟨μ, r, hμ, h₀, hr, ?_, ?_⟩
  · filter_upwards [he] with y hy
    filter_upwards [hy] with z h h' using (h (hf z h').1).2 (hf z h').2
  filter_upwards [hH, he] with y hy hy'
  have hh (z) (h : z ∈ 𝔻₀) := lifted hy (hg z h).1 hc h
  have ha (z) (h : z ∈ ball (0 : ℂ) r) := (hh z (hf z h).1).2.1 (hf z h).2
  refine ⟨?_, hy.1, fun z h => (hh z h).1, ha,
    lifted_deriv hy hr (fun {z} h => (hf z h).1) ha, hy.2.1⟩
  filter_upwards [hy'] with z h h' using (hh z h').2.2 _ (h h').1

end WP.Analysis.PlanarRegularity.Beltrami
