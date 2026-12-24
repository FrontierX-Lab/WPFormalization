import Papers.WP.Proof.HigherOrder.V5GaussianOrdinaryControlledDomain

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- A Cauchy circle strictly inside outer4r controls the ACTUAL inverse
Jacobian uniformly on inner2r. -/
lemma gaussian_inverse_jacobian_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (hlinear : ∀ Y ∈ D.domain, ∀ u : ℂ, ‖u‖ < 4*D.radius →
      ‖D.morseInverse (Y,u)‖ ≤ 2*‖u‖)
    (Y : ℂ) (hY : Y ∈ D.domain) (w : ℂ) (hw : ‖w‖ < 2*D.radius) :
    ‖deriv (fun u : ℂ => D.morseInverse (Y,u)) w‖ ≤ 8 := by
  let r : ℝ := D.radius
  have hr : 0 < r := D.radius_pos
  have hclosed (z : ℂ) (hz : z ∈ Metric.closedBall w r) : ‖z‖ < 4*r := by
    have hzw : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hn : ‖z‖ ≤ ‖z-w‖+‖w‖ := by simpa only [sub_add_cancel] using norm_add_le (z-w) w
    linarith only [hn,hzw,hw,hr]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => D.morseInverse (Y,z)) (Metric.closedBall w r) := by
    intro z hz
    have hb : z ∈ Metric.ball (0:ℂ) (4*D.radius) := by
      simpa only [Metric.mem_ball,dist_zero_right] using hclosed z hz
    exact (D.inverse_analytic (Y,z) ⟨hY,hb⟩).curry_right.differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : z ∈ Metric.sphere w r) : ‖D.morseInverse (Y,z)‖ ≤ 8*r := by
    have hzn := hclosed z (Metric.sphere_subset_closedBall hz)
    exact (hlinear Y hY z hzn).trans (by linarith only [hzn])
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl) hbound
  have he : (8*r)/r=8 := by field_simp
  exact hb.trans_eq he

end WP.HigherOrder.V5
