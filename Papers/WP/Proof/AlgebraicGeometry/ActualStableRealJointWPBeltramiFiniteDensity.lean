import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiFinitePatches

/-! Analytic coefficient families and smooth central density for finitely many motions. -/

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

variable {ι : Type} [Fintype ι] {Φ : ι → ℂ → ℂ} {τ : ι → X → ℂ}

theorem finite_family (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : ∀ i, HasCompactSupport (Φ i)) (hc : ∀ i, ContDiff ℝ 1 (Φ i))
    (hz : ∀ i, Φ i =ᶠ[𝓝 (G 0)] 0) (ht : ∀ i, AnalyticAt ℝ (τ i) x) (hx : ∀ i, τ i x = 0)
    (hsep : ∀ w, ∃ i, ∀ j, j ≠ i → Φ j =ᶠ[𝓝 w] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G (finitePatches Φ (fun i => τ i y)) 1 (H y)) :
    ∃ (μ : X → Coeff) (r : ℝ), AnalyticAt ℝ μ x ∧ μ x = 0 ∧ 0 < r ∧
      (∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ᵐ z, z ∈ 𝔻₀ → dbar (H y) z = μ y z * dz (H y) z) ∧
        H y 0 = 0 ∧ (∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 (H y) z) ∧
        (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧ deriv (H y) 0 ≠ 0 ∧
        ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ z : ↥𝔻₀, H y z = (u z).val := by
  choose μ hμ h₀ he using fun i =>
    cover_coefficients isOpen_ball hg (hs i) (hc i) (ht i) (hx i)
  have ho : (0 : ℂ) ∈ 𝔻₀ := mem_ball_self one_pos
  have hz' : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, Φ i =ᶠ[𝓝 (G z)] 0 := by
    refine eventually_all.mpr fun i => ?_
    exact ((hg 0 ho).1.continuousAt.eventually (hz i).eventuallyEq_nhds)
  obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.eventually_mem ho).and hz')
  refine ⟨fun y => ∑ i, μ i y, r, sum_analytic hμ _, by simp [h₀], hr, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr he] with y hy
    filter_upwards [eventually_all.mpr hy,
      Lp.coeFn_finsetSum Finset.univ fun i => μ i y] with z hv hM h
    rw [hM, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (hv i (hd h).1).2 ((hd h).2 i)
  filter_upwards [hH, eventually_all.mpr he] with y hy hy'
  have hh (z) (h : z ∈ 𝔻₀) := lifted hy (hg z h).1 (finite_smooth hc _) h
  have ha (z) (h : z ∈ ball (0 : ℂ) r) :=
    (hh z (hd h).1).2.1 (finite_off (hd h).2 _)
  refine ⟨?_, hy.1, fun z h => (hh z h).1, ha,
    lifted_deriv hy hr (fun {z} h => (hd h).1) ha, hy.2.1⟩
  filter_upwards [eventually_all.mpr hy',
    Lp.coeFn_finsetSum Finset.univ fun i => μ i y] with z hv hM hz
  rw [hM, Finset.sum_apply]
  exact (hh z hz).2.2 _ (finite_equation (m := fun i => μ i y z)
    (hg z hz).1.continuousAt (hsep _) fun i => hv i hz)

theorem finite_density (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : ∀ i, HasCompactSupport (Φ i)) (hc : ∀ i, ContDiff ℝ 1 (Φ i))
    (hz : ∀ i, Φ i =ᶠ[𝓝 (G 0)] 0) (ht : ∀ i, AnalyticAt ℝ (τ i) x) (hx : ∀ i, τ i x = 0)
    (hsep : ∀ w, ∃ i, ∀ j, j ≠ i → Φ j =ᶠ[𝓝 w] 0)
    (hH : ∀ᶠ y in 𝓝 x, LiftData G (finitePatches Φ (fun i => τ i y)) 1 (H y)) :
    ContDiffAt ℝ ∞ (fun y => ‖deriv (H y) 0‖ ^ 2) x ∧
      ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ AnalyticAt ℂ (H y) 0 ∧ deriv (H y) 0 ≠ 0 := by
  obtain ⟨μ, r, hm, h₀, hr, hk, hh⟩ :=
    finite_family hg hs hc hz ht hx hsep hH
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
