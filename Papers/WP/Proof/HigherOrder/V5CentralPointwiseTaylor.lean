import Papers.WP.Proof.HigherOrder.V5CentralDeformationJets
set_option maxHeartbeats 2500000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter
open scoped Topology

lemma fixed_central_deformation_coefficient_bound (L B:ℂ→ℂ) (R C D:ℝ)
    (hR:1 ≤ R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (t:ℝ) (n:ℕ) (hn:n ≤ 8) :
    ‖WP.coeff (fixedCentralDeformation L B t) n‖ ≤
      Real.exp (1+D)*(16*(C+1))^8*(1+t^2)^16 := by
  have hRpos:0 < R := lt_of_lt_of_le zero_lt_one hR
  have hrc:0 < fixedCentralRadius R C t := by unfold fixedCentralRadius;positivity
  obtain ⟨ha,hb⟩ := fixed_central_deformation_analytic_bounded L B R C D hRpos hC hL hL0 hL1 hL2 hLb hB hBb t
  have hc := coeff_norm_le_circle_bound (fixedCentralDeformation L B t) _ _ hrc ha.differentiableOn
    (fun z hz=>hb z (Metric.sphere_subset_closedBall hz)) n
  have he:Real.exp (1+D)/(fixedCentralRadius R C t)^n=
      Real.exp (1+D)*(16*(C+1)/R)^n*(1+t^2)^(2*n) := by
    unfold fixedCentralRadius
    simp only [div_pow,div_div_eq_mul_div,mul_pow,pow_mul]
    ring
  rw [he] at hc
  have hbase:0 ≤ 16*(C+1)/R := by positivity
  have hbasele:16*(C+1)/R ≤ 16*(C+1) := by
    apply (div_le_iff₀ hRpos).mpr
    exact le_mul_of_one_le_right (by positivity) hR
  have hbaseone:1 ≤ 16*(C+1) := by linarith
  have hp:(16*(C+1)/R)^n ≤ (16*(C+1))^8 :=
    (pow_le_pow_left₀ hbase hbasele n).trans (pow_le_pow_right₀ hbaseone hn)
  have hqone:1 ≤ 1+t^2 := by nlinarith [sq_nonneg t]
  have hq:(1+t^2)^(2*n) ≤ (1+t^2)^16 := pow_le_pow_right₀ hqone (by omega)
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le) hq
    (by positivity) (by positivity))

lemma fixed_central_model_gaussian_factor (L B:ℂ→ℂ) (hL:AnalyticAt ℂ L 0)
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ)) (t:ℝ) :
    Complex.exp (L ((t:ℂ)*Complex.I)+B ((t:ℂ)*Complex.I))=
      (Real.exp (-(1/2:ℝ)*t^2):ℂ)*fixedCentralDeformation L B t 1 := by
  rw [cubic_phase_quotient_factor L hL hL0 hL1 hL2 ((t:ℂ)*Complex.I)]
  dsimp only [fixedCentralDeformation]
  rw [Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  simp only [mul_one,mul_pow,Complex.I_sq]
  push_cast
  ring

lemma fixed_central_model_pointwise_taylor (L B:ℂ→ℂ) (R C D:ℝ)
    (hR:0 < R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (t:ℝ) (hwindow:2 ≤ fixedCentralRadius R C t) :
    ‖Complex.exp (L ((t:ℂ)*Complex.I)+B ((t:ℂ)*Complex.I))-
        (Real.exp (-(1/2:ℝ)*t^2):ℂ)*∑ n∈Finset.range 8,WP.coeff (fixedCentralDeformation L B t) n‖ ≤
      (2*Real.exp (1+D)*(16*(C+1)/R)^8)*(Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16) := by
  rw [fixed_central_model_gaussian_factor L B (hL 0 (Metric.mem_ball_self hR)) hL0 hL1 hL2,←mul_sub,norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le]
  have he := mul_le_mul_of_nonneg_left
    (fixed_central_deformation_taylor L B R C D hR hC hL hL0 hL1 hL2 hLb hB hBb t hwindow)
    (Real.exp_pos (-(1/2:ℝ)*t^2)).le
  exact he.trans_eq (by ring)
end WP.HigherOrder.V5
