import Papers.WP.Proof.HigherOrder.V5ActualGaussianControlledSeed

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- A fixed Cauchy circle yields the genuine uniform quadratic displacement
of the SAME literal normalizer, with constants before parameter and angle. -/
lemma gaussian_normalizer_quadratic_displacement (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (Y : ℂ) (hY : Y ∈ D.domain) (u : ℂ) (hu : ‖u‖ ≤ D.radius) :
    ‖gaussianNormalizingW D.phase (Y,u)-u‖ ≤ (2/D.radius)*‖u‖^2 := by
  let r : ℝ := D.radius
  let W : ℂ → ℂ := fun u => gaussianNormalizingW D.phase (Y,u)
  have hr : 0 < r := D.radius_pos
  have hdiff : DifferentiableOn ℂ W (Metric.closedBall 0 (2*r)) := by
    intro z hz
    have hzn : ‖z‖ ≤ 2*r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hzb : z ∈ Metric.ball (0:ℂ) (4*D.radius) := by
      simpa only [Metric.mem_ball,dist_zero_right] using hzn.trans_lt (by linarith only [hr])
    exact (D.normalizer_analytic (Y,z) ⟨hY,hzb⟩).curry_right.differentiableAt.differentiableWithinAt
  have hbound (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) (2*r)) : ‖W z‖ ≤ 4*r := by
    have hzn : ‖z‖=2*r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hz4 : ‖z‖ < 4*D.radius := by rw [hzn];linarith only [hr]
    calc
      _ ≤ 2*‖z‖ := (hgeo Y hY z hz4).2.1
      _ = 4*r := by rw [hzn];ring
  have hx := D.axis_normalization Y hY
  have hc0 : WP.coeff W 0=0 := by
    simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hx.2.2.2.2.2.2.2.2.1
  have hc1 : WP.coeff W 1=1 := by
    simpa only [WP.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using hx.2.2.2.2.2.2.2.2.2
  have hpoly : (∑ i ∈ Finset.range 2,WP.coeff W i*u^i)=u := by
    norm_num [Finset.sum_range_succ,hc0,hc1]
  have hhalf : (2*r)/2=r := by ring
  have ht := complex_taylor_remainder_bound W (2*r) (4*r) (by positivity) (by positivity)
    hdiff hbound 2 u (by rw [hhalf];exact hu)
  rw [hpoly] at ht
  have he : 2*(4*r)*(‖u‖/(2*r))^2=(2/r)*‖u‖^2 := by
    field_simp [hr.ne']
    ring
  exact ht.trans_eq he

end WP.HigherOrder.V5
