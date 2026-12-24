import Papers.WP.Proof.HigherOrder.V5CentralPolynomialIntegral
set_option maxHeartbeats 2800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter MeasureTheory
open scoped Topology

lemma central_taylor_density_norm_bound (L B:ℂ→ℂ) (R C D:ℝ)
    (hR:1 ≤ R) (hC:0 < C)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (t:ℝ) :
    ‖centralTaylorDensity L B t‖ ≤
      (8*Real.exp (1+D)*(16*(C+1))^8)*Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16 := by
  have hb (n:ℕ) (hn:n∈Finset.range 8) := fixed_central_deformation_coefficient_bound L B R C D hR hC hL hL0 hL1 hL2 hLb hB hBb t n
    (by have hh:=Finset.mem_range.mp hn;omega)
  unfold centralTaylorDensity
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-(1/2:ℝ)*t^2)*(∑ n∈Finset.range 8,‖WP.coeff (fixedCentralDeformation L B t) n‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-(1/2:ℝ)*t^2)*(∑ _n∈Finset.range 8,Real.exp (1+D)*(16*(C+1))^8*(1+t^2)^16) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (Real.exp_pos _).le
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

lemma central_integral_taylor_error (L B:ℂ→ℂ) (R C D T:ℝ)
    (hR:1 ≤ R) (hC:0 < C) (hT:0 ≤ T) (hTR:T < R)
    (hL:AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hL0:L 0=0) (hL1:WP.coeff L 1=0) (hL2:WP.coeff L 2=(1/2:ℂ))
    (hLb:∀ z:ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hB:AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hBb:∀ z:ℂ, ‖z‖ < R → ‖B z‖ ≤ D)
    (hwindow:∀ t:ℝ, |t| ≤ T → 2 ≤ fixedCentralRadius R C t)
    (hDi:Integrable (centralTaylorDensity L B)) :
    ‖(∫ t:ℝ in Icc (-T) T,Complex.exp (L ((t:ℂ)*Complex.I)+B ((t:ℂ)*Complex.I)))-
        ∫ t:ℝ,centralTaylorDensity L B t‖ ≤
      (2*Real.exp (1+D)*(16*(C+1)/R)^8)*
        (∫ t:ℝ,Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16)+
      (8*Real.exp (1+D)*(16*(C+1))^8)*Real.exp (-T^2/4)*
        (∫ t:ℝ,Real.exp (-(1/4:ℝ)*t^2)*(1+t^2)^16) := by
  have hRpos:0 < R := lt_of_lt_of_le zero_lt_one hR
  let J:ℝ→ℂ := fun t=>Complex.exp (L ((t:ℂ)*Complex.I)+B ((t:ℂ)*Complex.I))
  let K:ℝ := 2*Real.exp (1+D)*(16*(C+1)/R)^8
  let G:ℝ→ℝ := fun t=>Real.exp (-(1/2:ℝ)*t^2)*(1+t^2)^16
  have hK:0 ≤ K := by dsimp [K];positivity
  have hGi:Integrable G := central_gaussian_weight_integrable _ (by norm_num)
  have hJc:ContinuousOn J (Icc (-T) T) := by
    have harg:ContinuousOn (fun t:ℝ=>(t:ℂ)*Complex.I) (Icc (-T) T) := by fun_prop
    have hmem:MapsTo (fun t:ℝ=>(t:ℂ)*Complex.I) (Icc (-T) T) (Metric.ball 0 R) := by
      intro t ht
      simpa only [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
        (abs_le.mpr ht).trans_lt hTR
    exact ((hL.continuousOn.comp harg hmem).add (hB.continuousOn.comp harg hmem)).cexp
  have hJi:IntegrableOn J (Icc (-T) T) := hJc.integrableOn_Icc
  have hpoint:∀ t∈Icc (-T) T, ‖J t-centralTaylorDensity L B t‖ ≤ K*G t := by
    intro t ht
    exact fixed_central_model_pointwise_taylor L B R C D hRpos hC hL hL0 hL1 hL2 hLb hB hBb t (hwindow t (abs_le.mpr ht))
  have hbound:=norm_integral_le_of_norm_le (hGi.const_mul K).integrableOn
    (ae_restrict_of_forall_mem measurableSet_Icc hpoint)
  have htot:=setIntegral_le_integral (s:=Icc (-T) T) (hGi.const_mul K)
    (Eventually.of_forall (fun t=>mul_nonneg hK (central_gaussian_weight_nonneg _ t)))
  have hlocal:‖∫ t:ℝ in Icc (-T) T,J t-centralTaylorDensity L B t‖ ≤ K*(∫ t:ℝ,G t) := by
    exact hbound.trans (htot.trans_eq (integral_const_mul K G))
  have htail := central_gaussian_tail_integral_bound (centralTaylorDensity L B)
    (8*Real.exp (1+D)*(16*(C+1))^8) T (by positivity) hT
    (central_taylor_density_norm_bound L B R C D hR hC hL hL0 hL1 hL2 hLb hB hBb)
  have he:(∫ t:ℝ in Icc (-T) T,J t)-(∫ t:ℝ,centralTaylorDensity L B t)=
      (∫ t:ℝ in Icc (-T) T,J t-centralTaylorDensity L B t)-
        (∫ t:ℝ in (Icc (-T) T)ᶜ,centralTaylorDensity L B t) := by
    rw [integral_sub hJi hDi.integrableOn,←integral_add_compl (s:=Icc (-T) T) measurableSet_Icc hDi]
    ring
  change ‖(∫ t:ℝ in Icc (-T) T,J t)-(∫ t:ℝ,centralTaylorDensity L B t)‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hlocal htail)
end WP.HigherOrder.V5
