import Papers.WP.Proof.HigherOrder.V5GaussianExactContour

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_actual_finite_integrability (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (τ Cn : ℝ) (hcut : GaussianCutoffControl D τ Cn)
    (Y : ℂ) (hY : Y ∈ D.domain) (h : ℝ) (J : ℕ) :
    IntervalIntegrable (fun u : ℝ => gaussianFiniteSourceIntegrand L D h J Y u) volume (-τ) τ ∧
    IntervalIntegrable (fun w : ℝ => gaussianFiniteIntegrand L D h J Y w) volume (-τ) τ := by
  have hτ4 : τ < 4*D.radius := by linarith only [hcut.2.1,D.radius_pos]
  have hτ2 : τ < 2*D.radius := by linarith only [hcut.2.1,D.radius_pos]
  exact ⟨gaussian_interval_integrable_of_analytic _ _ _ hcut.1 hτ4
      (gaussian_finite_source_integrand_analytic p Ω U S Bc Yc ν D L hL h J Y hY),
    gaussian_interval_integrable_of_analytic _ _ _ hcut.1 hτ2
      (gaussian_finite_integrand_analytic p Ω U S Bc Yc ν D L hT h J Y hY)⟩

lemma gaussian_actual_connector_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (τ Cn C B : ℝ) (hcut : GaussianCutoffControl D τ Cn)
    (hCn : 0 ≤ Cn) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (Y : ℂ) (hY : Y ∈ D.domain) (h : ℝ) (hh : 0 < h) (J : ℕ)
    (hwindow : B*((J:ℝ)+1)/h ≤ 1/2) :
    ‖premorseIntegral L D h τ J Y-gaussianIntegral L D h τ J Y‖ ≤
      (4*C*Cn)*Real.sqrt h*τ^2*Real.exp (-h*τ^2/4) := by
  let F : ℂ → ℂ := gaussianFiniteIntegrand L D h J Y
  let am : ℂ := gaussianNormalizingW D.phase (Y,-(τ:ℂ))
  let ap : ℂ := gaussianNormalizingW D.phase (Y,(τ:ℂ))
  let E : ℝ := Real.exp (-h*τ^2/4)
  have hτ : 0 < τ := hcut.1
  have hτ2 : τ < 2*D.radius := by linarith only [hcut.2.1,D.radius_pos]
  have hneg : -(τ:ℂ) ∈ Metric.ball (0:ℂ) (2*D.radius) := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_neg,Complex.norm_of_nonneg hτ.le] using hτ2
  have hpos : (τ:ℂ) ∈ Metric.ball (0:ℂ) (2*D.radius) := by
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_of_nonneg hτ.le] using hτ2
  obtain ⟨hmap,hep,hem,hpath⟩ := hcut.2.2 Y hY
  have ham : am ∈ Metric.ball (0:ℂ) (2*D.radius) := by
    apply Metric.mem_ball.mpr
    simpa only [dist_zero_right] using hmap (-(τ:ℂ)) (by rw [norm_neg,Complex.norm_of_nonneg hτ.le])
  have hap : ap ∈ Metric.ball (0:ℂ) (2*D.radius) := by
    apply Metric.mem_ball.mpr
    simpa only [dist_zero_right] using hmap (τ:ℂ) (by rw [Complex.norm_of_nonneg hτ.le])
  have hpoint (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) (2*D.radius))
      (hsq : τ^2/2 ≤ (w^2).re) : ‖F w‖ ≤ 2*C*E := by
    have ha := gaussian_finite_amplitude_norm_bound p Ω U S Bc Yc ν D L C B hC hB hraw h hh J hwindow Y hY w hw
    have hexp : (-(h:ℂ)*w^2/2).re ≤ -h*τ^2/4 := by
      simp only [Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
        Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hh.le]
    calc ‖F w‖ = Real.exp (-(h:ℂ)*w^2/2).re*‖finiteGaussianAmplitude L D h J Y w‖ := by
           dsimp only [F,gaussianFiniteIntegrand]
           rw [norm_mul,Complex.norm_exp]
         _ ≤ E*(2*C) := mul_le_mul (Real.exp_le_exp.mpr hexp) ha (norm_nonneg _) (Real.exp_pos _).le
         _ = _ := by ring
  have hbm : ‖complexSegmentIntegral F (-(τ:ℂ)) am‖ ≤ (2*C*E)*(Cn*τ^2) := by
    apply (complexSegmentIntegral_norm_le F _ _ (2*C*E) (by dsimp [E]; positivity) ?_).trans
      (mul_le_mul_of_nonneg_left (by simpa only [sub_neg_eq_add] using hem) (by dsimp [E]; positivity))
    intro t ht
    exact hpoint _ (by
      simpa only [Complex.real_smul] using (convex_ball (0:ℂ) (2*D.radius)).add_smul_sub_mem hneg ham ht)
      (by simpa only [sub_neg_eq_add] using (hpath t ht).1)
  have hbp : ‖complexSegmentIntegral F ap (τ:ℂ)‖ ≤ (2*C*E)*(Cn*τ^2) := by
    apply (complexSegmentIntegral_norm_le F _ _ (2*C*E) (by dsimp [E]; positivity) ?_).trans
      (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hep) (by dsimp [E]; positivity))
    intro t ht
    exact hpoint _ (by
      simpa only [Complex.real_smul] using (convex_ball (0:ℂ) (2*D.radius)).add_smul_sub_mem hap hpos ht)
      ((hpath t ht).2)
  have hsum : ‖complexSegmentIntegral F (-(τ:ℂ)) am+complexSegmentIntegral F ap (τ:ℂ)‖ ≤
      4*C*Cn*τ^2*E := by
    exact (norm_add_le _ _).trans ((add_le_add hbm hbp).trans_eq (by ring))
  rw [gaussian_exact_contour_deformation p Ω U S Bc Yc ν D L hL hT τ Cn hcut Y hY h J,norm_mul,norm_neg]
  simp only [norm_div,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg h),
    Complex.norm_of_nonneg Real.pi_pos.le]
  norm_num only [Complex.norm_ofNat]
  have hfac : Real.sqrt h/(2*Real.pi) ≤ Real.sqrt h :=
    div_le_self (Real.sqrt_nonneg h) (by linarith only [Real.pi_gt_three])
  calc _ ≤ (Real.sqrt h/(2*Real.pi))*(4*C*Cn*τ^2*E) :=
           mul_le_mul_of_nonneg_left hsum (by positivity)
       _ ≤ Real.sqrt h*(4*C*Cn*τ^2*E) := mul_le_mul_of_nonneg_right hfac (by dsimp [E]; positivity)
       _ = _ := by dsimp [E]; ring

end WP.HigherOrder.V5
