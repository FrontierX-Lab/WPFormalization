import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLiftData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathPaste

/-! Smooth normalized disk coordinates from the finitely many local equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem Working.data (h : Working x H 𝔻₀)
    (hc : ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ ∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, H y w = (u w).val)
    (hd : ∀ᶠ q : E × ℂ in 𝓝 (x, (0 : ℂ)), DifferentiableAt ℂ (H q.1) q.2) :
    ∃ (μ : E → Coeff) (r : ℝ), AnalyticAt ℝ μ x ∧ μ x = 0 ∧ 0 < r ∧
      (∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0) ∧
      ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r := by
  obtain ⟨μ,hμ,h₀,he⟩ := h
  have ht : AnalyticAt ℝ μ x := ((hμ.contDiffAt (n := ω)).restrict_scalars ℝ).analyticAt
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (hd.and
    (continuousAt_snd.eventually (ball_mem_nhds (0 : ℂ) one_pos)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  have hm : ∀ᶠ y in 𝓝 x, (∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z) ∧
      (∀ z ∈ ball (0 : ℂ) r, z ∈ 𝔻₀ ∧ deriv (H y) z ≠ 0) := by
    filter_upwards [hU,hc] with y hy hy'
    obtain ⟨u,hu⟩ := hy'.2
    have ha : DifferentiableOn ℂ (H y) (ball (0 : ℂ) r) :=
      fun z hz => (h (show (y,z) ∈ _ from ⟨hy,hb hz⟩)).1.differentiableWithinAt
    refine ⟨fun z hz => (ha z hz).differentiableAt (isOpen_ball.mem_nhds hz),?_⟩
    intro z hz
    have h₁ : z ∈ 𝔻₀ := (h (show (y,z) ∈ _ from ⟨hy,hb hz⟩)).2
    exact ⟨h₁, Uniformization.deriv_ne_zero_of_injOn (ha.analyticOnNhd isOpen_ball z hz)
      (isOpen_ball.mem_nhds h₁) (homeo_at hu).2.2⟩
  refine ⟨μ,r,ht,h₀,hr,?_,?_⟩
  · filter_upwards [hm,he] with y hy hy'
    filter_upwards [hy'.2] with z hz hz'
    obtain ⟨ho,hd⟩ := hy.2 z hz'
    have ha := hz.1 ho
    rw [(plane_holomorphic (hy.1 z hz')).1,(plane_holomorphic (hy.1 z hz')).2] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_right (mul_ne_zero two_ne_zero hd)
  filter_upwards [hm,hc,he] with y hy hy' he'
  exact ⟨he'.2.mono fun _ h => h.1,hy'.1,he'.1,hy.1,(hy.2 _ (mem_ball_self hr)).2,hy'.2⟩

end WP.Analysis.PlanarRegularity.Beltrami
