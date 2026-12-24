import Papers.WP.Proof.Analysis.WPInstantonContour
import Papers.WP.Proof.Analysis.ComplexKernelCalculus
import Papers.WP.Proof.Analysis.QuadraticRemainder
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

def cubicPhaseQuotient (L:ℂ→ℂ) : ℂ→ℂ := dslope (dslope (dslope L 0) 0) 0

lemma cubic_phase_quotient_analytic (L:ℂ→ℂ) (R:ℝ) (hR:0 < R)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R)) :
    AnalyticOnNhd ℂ (cubicPhaseQuotient L) (Metric.ball 0 R) := by
  have hz:(0:ℂ)∈Metric.ball 0 R := Metric.mem_ball_self hR
  exact dslope_analyticOnNhd_complex _ Metric.isOpen_ball _
    (dslope_analyticOnNhd_complex _ Metric.isOpen_ball _
      (dslope_analyticOnNhd_complex _ Metric.isOpen_ball L hL 0 hz) 0 hz) 0 hz

lemma cubic_phase_quotient_coefficient (L:ℂ→ℂ) (hL:AnalyticAt ℂ L 0) (n:ℕ) :
    WP.coeff (cubicPhaseQuotient L) n=WP.coeff L (n+3) := by
  rw [cubicPhaseQuotient,coeff_dslope_zero _
    (analyticAt_dslope_zero _ (analyticAt_dslope_zero L hL)),
    coeff_dslope_zero _ (analyticAt_dslope_zero L hL),coeff_dslope_zero L hL]

lemma cubic_phase_quotient_factor (L:ℂ→ℂ) (hL:AnalyticAt ℂ L 0)
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ)) (z:ℂ) :
    L z=(1/2:ℂ)*z^2+z^3*cubicPhaseQuotient L z := by
  have hd1:dslope L 0 0=0 := by
    simpa only [dslope_same,WP.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using hL1
  have hdc := coeff_dslope_zero L hL 1
  have hd2:dslope (dslope L 0) 0 0=(1/2:ℂ) := by
    simpa only [dslope_same,WP.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using hdc.trans hL2
  have h1 := sub_smul_dslope L (0:ℂ) z
  have h2 := sub_smul_dslope (dslope L 0) (0:ℂ) z
  have h3 := sub_smul_dslope (dslope (dslope L 0) 0) (0:ℂ) z
  simp only [sub_zero,smul_eq_mul,hL0,hd1,hd2] at h1 h2 h3
  change z*cubicPhaseQuotient L z=dslope (dslope L 0) 0 z-1/2 at h3
  linear_combination -h1-z*h2-z^2*h3

lemma cubic_phase_quotient_bound (L:ℂ→ℂ) (R C:ℝ) (hR:0 < R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2) :
    ∀ z:ℂ, ‖z‖ ≤ R/4 → ‖cubicPhaseQuotient L z‖ ≤ 4*C/R := by
  have hLa := hL 0 (Metric.mem_ball_self hR)
  have hdiff:DifferentiableOn ℂ L (Metric.closedBall 0 (R/2)) := by
    intro z hz
    have hn:‖z‖ ≤ R/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hzb:z∈Metric.ball (0:ℂ) R := by
      simpa only [Metric.mem_ball,dist_zero_right] using (hn.trans_lt (half_lt_self hR))
    exact (hL z hzb).differentiableAt.differentiableWithinAt
  have hcircle:∀ z∈Metric.sphere (0:ℂ) (R/2), ‖L z‖ ≤ C*(R/2)^2 := by
    intro z hz
    have hn:‖z‖=R/2 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    simpa only [hn] using hb z (by rw [hn];exact half_lt_self hR)
  intro z hz
  by_cases hz0:z=0
  · subst z
    have he:cubicPhaseQuotient L 0=WP.coeff L 3 := by
      have hc := cubic_phase_quotient_coefficient L hLa 0
      simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,zero_add] using hc
    rw [he]
    have hc := coeff_norm_le_circle_bound L (R/2) (C*(R/2)^2) (half_pos hR) hdiff hcircle 3
    have hsim:C*(R/2)^2/(R/2)^3=2*C/R := by field_simp
    rw [hsim] at hc
    exact hc.trans (by apply div_le_div_of_nonneg_right _ hR.le;linarith)
  · have hn:0 < ‖z‖^3 := pow_pos (norm_pos_iff.mpr hz0) _
    have he := complex_quadratic_remainder_bound L (R/2) (C*(R/2)^2)
      (half_pos hR) (by positivity) hdiff hcircle z (by linarith)
    have hLzero:WP.coeff L 0=0 := by
      simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hL0
    rw [hLzero,hL1,hL2,zero_mul,zero_add,zero_add,
      cubic_phase_quotient_factor L hLa hL0 hL1 hL2 z,add_sub_cancel_left,
      norm_mul,norm_pow] at he
    have hsim:2*(C*(R/2)^2)/(R/2)^3=4*C/R := by field_simp;ring
    rw [hsim] at he
    exact (mul_le_mul_iff_left₀ hn).mp (by simpa only [mul_comm] using he)
end WP.HigherOrder.V5
