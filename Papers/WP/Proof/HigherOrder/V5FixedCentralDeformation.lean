import Papers.WP.Proof.HigherOrder.V5CubicPhaseQuotient
import Papers.WP.Proof.Analysis.UniformTaylorRemainder
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

def fixedCentralDeformation (L B:ℂ→ℂ) (t:ℝ) (z:ℂ) : ℂ :=
  Complex.exp ((((t:ℂ)*Complex.I)^3*z)*cubicPhaseQuotient L (((t:ℂ)*Complex.I)*z)+
    B (((t:ℂ)*Complex.I)*z))

def fixedCentralRadius (R C t:ℝ) : ℝ := R/(16*(C+1)*(1+t^2)^2)

lemma real_cubic_weight_bound (t:ℝ) : |t| ≤ (1+t^2)^2 ∧ |t|^3 ≤ (1+t^2)^2 := by
  have hq:1 ≤ 1+t^2 := by nlinarith [sq_nonneg t]
  have ht:|t| ≤ 1+t^2 := by nlinarith [sq_nonneg (|t|-1),sq_abs t]
  constructor
  · exact ht.trans (le_self_pow₀ hq (by norm_num:2≠0))
  · calc
      |t|^3=|t| *t^2 := by rw [pow_succ,sq_abs];ring
      _ ≤ (1+t^2)*(1+t^2) := mul_le_mul ht (by linarith) (sq_nonneg t) (by positivity)
      _ = (1+t^2)^2 := by ring

lemma fixed_central_radius_geometry (R C t:ℝ) (hR:0 < R) (hC:0 < C)
    (z:ℂ) (hz:‖z‖ ≤ fixedCentralRadius R C t) :
    0 < fixedCentralRadius R C t ∧ ‖((t:ℂ)*Complex.I)*z‖ ≤ R/4 ∧
      (|t|^3*‖z‖)*(4*C/R) ≤ 1 := by
  let q:ℝ := (1+t^2)^2
  let B:ℝ := 16*(C+1)
  have hq:0 < q := by dsimp [q];positivity
  have hB:0 < B := by dsimp [B];positivity
  have hB4:4 ≤ B := by dsimp [B];linarith
  have hBC:4*C ≤ B := by dsimp [B];linarith
  have hzp:0 < fixedCentralRadius R C t := by unfold fixedCentralRadius;positivity
  have hzn:‖z‖ ≤ R/(B*q) := hz
  have ht := real_cubic_weight_bound t
  have harg:‖((t:ℂ)*Complex.I)*z‖ ≤ R/B := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ q*(R/(B*q)) := mul_le_mul ht.1 hzn (norm_nonneg z) hq.le
      _ = R/B := by field_simp
  refine ⟨hzp,harg.trans (div_le_div_of_nonneg_left hR.le (by norm_num) hB4),?_⟩
  have hp:|t|^3*‖z‖ ≤ R/B := by
    calc
      _ ≤ q*(R/(B*q)) := mul_le_mul ht.2 hzn (norm_nonneg z) hq.le
      _ = R/B := by field_simp
  calc
    _ ≤ (R/B)*(4*C/R) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = (4*C)/B := by field_simp
    _ ≤ 1 := (div_le_one hB).mpr hBC

lemma fixed_central_deformation_analytic_bounded (L B:ℂ→ℂ) (R C D:ℝ)
    (hR:0 < R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (t:ℝ) :
    AnalyticOnNhd ℂ (fixedCentralDeformation L B t) (Metric.closedBall 0 (fixedCentralRadius R C t)) ∧
      ∀ z∈Metric.closedBall (0:ℂ) (fixedCentralRadius R C t),
        ‖fixedCentralDeformation L B t z‖ ≤ Real.exp (1+D) := by
  have hH := cubic_phase_quotient_analytic L R hR hL
  have hHb := cubic_phase_quotient_bound L R C hR hC hL hL0 hL1 hL2 hLb
  have hpoint (z:ℂ) (hz:z∈Metric.closedBall (0:ℂ) (fixedCentralRadius R C t)) :
      ‖((t:ℂ)*Complex.I)*z‖ ≤ R/4 :=
    (fixed_central_radius_geometry R C t hR hC z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).2.1
  have hmem (z:ℂ) (hz:z∈Metric.closedBall (0:ℂ) (fixedCentralRadius R C t)) :
      ((t:ℂ)*Complex.I)*z∈Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right] using (hpoint z hz).trans_lt (by linarith)
  constructor
  · intro z hz
    have harg:AnalyticAt ℂ (fun w:ℂ=>((t:ℂ)*Complex.I)*w) z := by fun_prop
    exact (((analyticAt_const.mul analyticAt_id).mul ((hH _ (hmem z hz)).comp harg)).add
      ((hB _ (hmem z hz)).comp harg)).cexp
  · intro z hz
    have hnorm : ‖(((t:ℂ)*Complex.I)^3*z)*cubicPhaseQuotient L (((t:ℂ)*Complex.I)*z)‖ ≤ 1 := by
      rw [norm_mul,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hHb _ (hpoint z hz)) (by positivity)).trans
        (fixed_central_radius_geometry R C t hR hC z
          (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).2.2
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      ((norm_add_le _ _).trans (add_le_add hnorm (hBb _
        (by simpa only [Metric.mem_ball,dist_zero_right] using hmem z hz)))))

lemma fixed_central_deformation_taylor (L B:ℂ→ℂ) (R C D:ℝ)
    (hR:0 < R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (t:ℝ) (hwindow:2 ≤ fixedCentralRadius R C t) :
    ‖fixedCentralDeformation L B t 1-∑ n∈Finset.range 8,WP.coeff (fixedCentralDeformation L B t) n‖ ≤
      2*Real.exp (1+D)*(16*(C+1)/R)^8*(1+t^2)^16 := by
  obtain ⟨ha,hb⟩ := fixed_central_deformation_analytic_bounded L B R C D hR hC hL hL0 hL1 hL2 hLb hB hBb t
  have hr:0 < fixedCentralRadius R C t := lt_of_lt_of_le (by norm_num: (0:ℝ)<2) hwindow
  have he := complex_taylor_remainder_bound (fixedCentralDeformation L B t)
    (fixedCentralRadius R C t) (Real.exp (1+D)) hr (Real.exp_pos _).le ha.differentiableOn
    (fun z hz=>hb z (Metric.sphere_subset_closedBall hz)) 8 1 (by simpa using (show (1:ℝ) ≤ fixedCentralRadius R C t/2 by linarith))
  simp only [one_pow,mul_one,norm_one,one_div] at he
  apply he.trans_eq
  unfold fixedCentralRadius
  rw [inv_div,div_pow,mul_pow,mul_pow,←pow_mul]
  ring
end WP.HigherOrder.V5
