import Papers.WP.Proof.HigherOrder.V5GaussianActualConnectorBound
import Papers.WP.Proof.HigherOrder.V5GaussianRawTaylorRemainder

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_actual_integral_eq_finite_sum (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (τ : ℝ) (hτ : 0 ≤ τ) (hτr : τ < 2*D.radius)
    (Y : ℂ) (hY : Y ∈ D.domain) (h : ℝ) (J : ℕ) :
    gaussianIntegral L D h τ J Y=(1/(2*(Real.pi:ℂ)))*
      ∑ s ∈ Finset.range (J+1),gaussianAmplitudeIntegral
        (fun s w => gaussianTransformedAmplitude L D s (Y,w)) h τ s := by
  let f : ℕ → ℂ → ℂ := fun s w => gaussianTransformedAmplitude L D s (Y,w)
  have he := finiteMorseSource_gaussian_eq f h τ (2*D.radius) J hτ hτr
    (fun s _hs w hw => (hT s (Y,w) ⟨hY,hw⟩).curry_right.differentiableAt.differentiableWithinAt)
  have hfunc : (fun w : ℝ => Complex.exp (-(h:ℂ)*(w:ℂ)^2/2)*finiteGaussianAmplitude L D h J Y w)=
      (fun w : ℝ => Complex.exp ((h:ℂ)*(-(w:ℂ)^2/2))*finiteMorseAmplitude f h J w) := by
    funext w
    have ha : finiteGaussianAmplitude L D h J Y w=finiteMorseAmplitude f h J w :=
      gaussian_finite_sum_eq_morse f h J w
    rw [ha]
    congr 2
    ring
  calc _ = (1/(2*(Real.pi:ℂ)))*finiteMorseSourceIntegral (fun w : ℂ => -w^2/2) f h τ J := by
             unfold gaussianIntegral finiteMorseSourceIntegral
             rw [hfunc]
             push_cast
             ring
       _ = _ := by rw [he]

/-- All actual transformed amplitudes have a uniform single-factorial finite
Gaussian extraction on a linear K range. The source's original finite J is
retained, with only its actual native budget. -/
lemma gaussian_actual_finite_model_remainder (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (τ : ℝ) (hτ : 0 < τ) (hτr : τ < D.radius) :
    ∃ A E cp H : ℝ, 0 < A ∧ 0 < E ∧ 0 < cp ∧ 0 < H ∧
      ∀ Y ∈ D.domain, ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J →
      B*((J:ℝ)+1)/h ≤ 1/2 → (K:ℝ) ≤ cp*h →
      ‖gaussianIntegral L D h τ J Y-(1/Real.sqrt (2*Real.pi):ℂ)*
        ∑ n ∈ Finset.range (K+1),gaussianNumeratorCoefficient L D n Y/(h:ℂ)^n‖ ≤
          A*E^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  let R : ℝ := D.radius+τ
  have hR : 0 < R := by dsimp [R]; linarith only [D.radius_pos,hτ]
  have hR2 : R < 2*D.radius := by dsimp [R]; linarith only [hτr]
  have hτR : τ ≤ R/2 := by dsimp [R]; linarith only [hτr]
  obtain ⟨A,E,cp,H,hA,hE,hcp,hH,hmodel⟩ :=
    gaussian_model_uniform_gevrey_one_linear_window C B R τ hC hB hR hτ hτR
  refine ⟨A,E,cp,H,hA,hE,hcp,hH,?_⟩
  intro Y hY h hhH J K hKJ hwindow hK
  let f : ℕ → ℂ → ℂ := fun s w => gaussianTransformedAmplitude L D s (Y,w)
  have hdiff : ∀ s, DifferentiableOn ℂ (f s) (Metric.closedBall 0 R) := by
    intro s w hw
    exact (hT s (Y,w) ⟨hY,(Metric.closedBall_subset_ball hR2) hw⟩).curry_right.differentiableAt.differentiableWithinAt
  have hbound : ∀ s w, w ∈ Metric.closedBall (0:ℂ) R → ‖f s w‖ ≤ C*B^s*(s.factorial:ℝ) := by
    intro s w hw
    exact gaussian_transformed_bound_of_raw p Ω U S Bc Yc ν D L C B hC hB hraw s Y hY w
      ((Metric.closedBall_subset_ball hR2) hw)
  have hm := hmodel f hdiff hbound h hhH J K hKJ hwindow hK
  have hpoly : (1/(2*(Real.pi:ℂ)))*
      (∑ s ∈ Finset.range (K+1),gaussianPolynomialAmplitude f h K s)=
      (1/Real.sqrt (2*Real.pi):ℂ)*
        ∑ n ∈ Finset.range (K+1),gaussianNumeratorCoefficient L D n Y/(h:ℂ)^n := by
    rw [gaussian_polynomial_amplitudes_regroup]
    simp_rw [gaussian_numerator_eq_model_coefficient p Ω U S Bc Yc ν D L]
    rw [←mul_assoc]
    congr 1
    have hc := gaussian_normalization_constant
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hc
  rw [gaussian_actual_integral_eq_finite_sum p Ω U S Bc Yc ν D L hT τ hτ.le
    (hτr.trans (by linarith only [D.radius_pos])) Y hY h J,←hpoly,←mul_sub,norm_mul]
  have hfac : ‖(1/(2*(Real.pi:ℂ)))‖ ≤ 1 := by
    simp only [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le]
    exact (div_le_one (by positivity)).mpr (by linarith only [Real.pi_gt_three])
  exact (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans (by simpa only [one_mul] using hm)

lemma gaussian_actual_unused_amplitudes (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (τ : ℝ) (hτ : 0 < τ) (hτr : τ < D.radius)
    (Y : ℂ) (hY : Y ∈ D.domain) (h : ℝ) (hh : 0 < h) (J K : ℕ) (hKJ : K ≤ J)
    (hwindow : B*((J:ℝ)+1)/h ≤ 1/2) :
    ‖gaussianIntegral L D h τ J Y-gaussianIntegral L D h τ K Y‖ ≤
      (2*C*Real.sqrt (2*Real.pi))*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  let f : ℕ → ℂ → ℂ := fun s w => gaussianTransformedAmplitude L D s (Y,w)
  have hbound : ∀ s x, x ∈ Icc (-τ) τ → ‖f s x‖ ≤ C*B^s*(s.factorial:ℝ) := by
    intro s x hx
    apply gaussian_transformed_bound_of_raw p Ω U S Bc Yc ν D L C B hC hB hraw s Y hY x
    have hn : |x| ≤ τ := abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩
    have hτ2 : τ < 2*D.radius := by linarith only [hτr,D.radius_pos]
    simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hn.trans_lt hτ2
  have ht := gaussian_gevrey_one_unused_amplitude_family f C B τ h hC hB hh hbound J K hwindow
  have hs : (∑ s ∈ Finset.range (J+1),gaussianAmplitudeIntegral f h τ s)-
      (∑ s ∈ Finset.range (K+1),gaussianAmplitudeIntegral f h τ s)=
      ∑ n ∈ Finset.range (J-K),gaussianAmplitudeIntegral f h τ (K+1+n) := by
    have he := Finset.sum_range_add_sum_Ico (gaussianAmplitudeIntegral f h τ) (m := K+1) (n := J+1) (by omega)
    rw [Finset.sum_Ico_eq_sum_range,show J+1-(K+1)=J-K by omega] at he
    rw [←he]
    ring
  have hτ2 : τ < 2*D.radius := by linarith only [hτr,D.radius_pos]
  rw [gaussian_actual_integral_eq_finite_sum p Ω U S Bc Yc ν D L hT τ hτ.le hτ2 Y hY h J,
    gaussian_actual_integral_eq_finite_sum p Ω U S Bc Yc ν D L hT τ hτ.le hτ2 Y hY h K,←mul_sub,hs,norm_mul]
  have hfac : ‖(1/(2*(Real.pi:ℂ)))‖ ≤ 1 := by
    simp only [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg Real.pi_pos.le]
    exact (div_le_one (by positivity)).mpr (by linarith only [Real.pi_gt_three])
  exact (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans (by simpa only [one_mul,gaussianAmplitudeIntegral] using ht)

end WP.HigherOrder.V5
