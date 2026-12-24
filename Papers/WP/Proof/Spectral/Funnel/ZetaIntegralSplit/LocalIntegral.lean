import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Dominated

/-! LOCAL holomorphic parameter integration. Only a compact-disk
majorant is required; no growth bound in a full vertical strip. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ZetaSplit
open MeasureTheory Set Filter Complex Metric IntegratedAnalytic
open scoped _root_.Topology

theorem analytic_integral_of_local_majorant {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (f : ℂ → α → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hm : ∀ z, AEStronglyMeasurable (f z) mu)
    (hd : ∀ s, AnalyticOnNhd ℂ (fun z => f z s) U)
    (hb : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ closedBall z (2 * r) ⊆ U ∧
      ∃ H : α → ℝ, Integrable H mu ∧
        ∀ᵐ s ∂mu, ∀ w ∈ closedBall z (2 * r), ‖f w s‖ ≤ H s) :
    AnalyticOnNhd ℂ (fun z => ∫ s, f z s ∂mu) U := by
  have hdiff : DifferentiableOn ℂ (fun z => ∫ s, f z s ∂mu) U := by
    intro z hz
    obtain ⟨r, hr, hclosed, H, hH, hbound⟩ := hb z hz
    have hball (w : ℂ) (hw : w ∈ ball z r) : closedBall w r ⊆ closedBall z (2 * r) := by
      intro v hv
      apply mem_closedBall.mpr
      have ht := dist_triangle v w z
      have h1 := mem_closedBall.mp hv
      have h2 := mem_ball.mp hw
      linarith
    have hwU (w : ℂ) (hw : w ∈ ball z r) : w ∈ U :=
      hclosed (hball w hw (mem_closedBall_self hr.le))
    have hderivbound : ∀ᵐ s ∂mu, ∀ w ∈ ball z r,
        ‖deriv (fun q => f q s) w‖ ≤ H s / r := by
      filter_upwards [hbound] with s hs
      intro w hw
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((hd s).differentiableOn.diffContOnCl_ball ((hball w hw).trans hclosed))
      intro q hq
      exact hs q (hball w hw (sphere_subset_closedBall hq))
    have hmeas := aestronglyMeasurable_param_deriv mu f z hm
      (fun s => (hd s z hz).differentiableAt)
    have hint : Integrable (f z) mu := hH.mono' (hm z)
      (hbound.mono (fun s hs => hs z (mem_closedBall_self (by positivity))))
    have hpoint (s : α) (w : ℂ) (hw : w ∈ ball z r) :
        HasDerivAt (fun q => f q s) (deriv (fun q => f q s) w) w :=
      (hd s w (hwU w hw)).differentiableAt.hasDerivAt
    have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := fun w s => deriv (fun q => f q s) w)
      (bound := fun s => H s / r) (ball_mem_nhds z hr)
      (Eventually.of_forall hm) hint hmeas hderivbound (hH.div_const r)
      (Eventually.of_forall hpoint)
    exact hh.2.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd hU

end WP.V5.Spectral.ZetaSplit
