import Papers.WP.Proof.Local.V5Uniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiLifting

/-! Regularity and the differential equation for the actual lifts of a moving chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal ContDiff Ring ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami


local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
variable {G φ H : ℂ → ℂ} {z t : ℂ}

def LiftData (G φ : ℂ → ℂ) (t : ℂ) (H : ℂ → ℂ) : Prop :=
  H 0 = 0 ∧ (∃ u : ↥𝔻₀ ≃ₜ ↥𝔻₀, ∀ w : ↥𝔻₀, H w = (u w).val) ∧
  ∃ L : ℂ → ℂ, (∀ w ∈ 𝔻₀, AnalyticAt ℂ L w ∧ deriv L w ≠ 0) ∧
    ∀ w ∈ 𝔻₀, L (H w) = shift G φ t w

theorem lifted (h : LiftData G φ t H) (hg : AnalyticAt ℂ G z) (hc : ContDiff ℝ 1 φ)
    (hz : z ∈ 𝔻₀) :
    ContDiffAt ℝ 1 H z ∧ (φ =ᶠ[𝓝 (G z)] 0 → DifferentiableAt ℂ H z) ∧
    ∀ m : ℂ, dbar (shift G φ t) z = m * dz (shift G φ t) z → dbar H z = m * dz H z := by
  obtain ⟨_, ⟨u, hu⟩, L, hL, he⟩ := h
  obtain ⟨hm, hh, _⟩ := homeo_at hu
  obtain ⟨B, hb, he'⟩ := lift_germ isOpen_ball hz hm
    (hh.continuousAt (isOpen_ball.mem_nhds hz)) hL he
  have hr := post_regular hg hc hb he'
  refine ⟨hr.1, hr.2, fun m => postcompose ?_ hb.differentiableAt he'⟩
  have hd := hg.differentiableAt.restrictScalars ℝ
  exact hd.add (((hc.differentiable one_ne_zero (G z)).comp z hd).const_mul t)

theorem lifted_deriv (h : LiftData G φ t H) {r : ℝ} (hr : 0 < r)
    (hr' : ball (0 : ℂ) r ⊆ 𝔻₀)
    (hh : ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ H z) :
    deriv H 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := h.2.1
  have ha : DifferentiableOn ℂ H (ball 0 r) := fun z hz => (hh z hz).differentiableWithinAt
  have hz := mem_ball_self (x := (0 : ℂ)) hr
  exact Uniformization.deriv_ne_zero_of_injOn (ha.analyticOnNhd isOpen_ball 0 hz)
    (isOpen_ball.mem_nhds (hr' hz)) (homeo_at hu).2.2

end WP.Analysis.PlanarRegularity.Beltrami
