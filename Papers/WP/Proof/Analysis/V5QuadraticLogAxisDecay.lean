import Papers.WP.Proof.Analysis.QuadraticRemainder

noncomputable section
namespace WP.Analysis.V5
open Set

lemma quadratic_log_axis_decay (L : ℂ → ℂ) (R C : ℝ) (hR : 0 < R) (hC : 0 < C)
    (hLa : AnalyticOnNhd ℂ L (Metric.ball 0 R)) (hL0 : L 0 = 0)
    (hL1 : WP.coeff L 1 = 0) (hL2 : WP.coeff L 2 = (1/2:ℂ))
    (hLb : ∀ w : ℂ, ‖w‖ < R → ‖L w‖ ≤ C*‖w‖^2)
    (t : ℝ) (ht : |t| ≤ R/4) (hsmall : 16*C*|t| ≤ R) :
    ‖Complex.exp (L ((t:ℂ)*Complex.I))‖ ≤ Real.exp (-t^2/4) := by
  have hhalf : 0 < R/2 := half_pos hR
  have hdiff : DifferentiableOn ℂ L (Metric.closedBall 0 (R/2)) := by
    intro z hz
    have hn : ‖z‖ ≤ R/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hLa z (by simpa only [Metric.mem_ball,dist_zero_right] using hn.trans_lt (half_lt_self hR))).differentiableAt.differentiableWithinAt
  have hbound : ∀ z ∈ Metric.sphere (0:ℂ) (R/2), ‖L z‖ ≤ C*(R/2)^2 := by
    intro z hz
    have hn : ‖z‖ = R/2 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    simpa only [hn] using hLb z (by rw [hn]; exact half_lt_self hR)
  have hnorm : ‖(t:ℂ)*Complex.I‖ = |t| := by simp
  have he := complex_quadratic_remainder_bound L (R/2) (C*(R/2)^2) hhalf
    (by positivity) hdiff hbound ((t:ℂ)*Complex.I) (by rw [hnorm];linarith)
  have hz : WP.coeff L 0 = 0 := by simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hL0
  have hterm : (1/2:ℂ)*((t:ℂ)*Complex.I)^2 = ((-t^2/2:ℝ):ℂ) := by
    simp only [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [hz,hL1,hL2,zero_mul,zero_add,hterm,hnorm] at he
  simp only [zero_add] at he
  have hs : 2*(C*(R/2)^2)/(R/2)^3 = 4*C/R := by field_simp;ring
  rw [hs] at he
  have hpow : |t|^3 = |t| *t^2 := by rw [pow_succ,sq_abs];ring
  have herror : 4*C/R*|t|^3 ≤ t^2/4 := by
    rw [hpow]
    have hcoef : 4*C*|t|/R ≤ 1/4 := (div_le_iff₀ hR).2 (by linarith)
    convert mul_le_mul_of_nonneg_right hcoef (sq_nonneg t) using 1 <;> ring
  have hre := (Complex.re_le_norm (L ((t:ℂ)*Complex.I)-((-t^2/2:ℝ):ℂ))).trans (he.trans herror)
  simp only [Complex.sub_re,Complex.ofReal_re] at hre
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  linarith

end WP.Analysis.V5
