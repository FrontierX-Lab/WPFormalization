import Papers.WP.Proof.HigherOrder.V5GaussianJacobianBound

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

lemma gaussian_transformed_amplitude_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL : ∀ s, AnalyticOnNhd ℂ (L s) Ω) (s : ℕ) :
    AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)) := by
  intro v hv
  have hvn : ‖v.2‖ < 2*D.radius := by simpa only [Metric.mem_ball,dist_zero_right] using hv.2
  have houter : v.2 ∈ Metric.ball (0:ℂ) (4*D.radius) := by
    have hr := D.radius_pos
    simpa only [Metric.mem_ball,dist_zero_right] using hvn.trans (by linarith only [hr])
  have hUa := D.inverse_analytic v ⟨hv.1,houter⟩
  let T : ℂ × ℂ → ℂ × ℂ := fun w => (w.1,D.morseInverse w)
  have hTa : AnalyticAt ℂ T v := analyticAt_fst.prod hUa
  have hi := D.inverse_equations v.1 hv.1 v.2 hvn
  have hTmem : T v ∈ D.domain ×ˢ Metric.ball 0 (4*D.radius) :=
    ⟨hv.1,by simpa only [Metric.mem_ball,dist_zero_right] using hi.1⟩
  have hqT := (D.q_analytic (T v) hTmem).comp (f := T) (x := v) hTa
  let J : ℂ × ℂ → ℂ := fun w => gaussianTiltedParameter D.q (T w)
  have hJa : AnalyticAt ℂ J v := analyticAt_const.sub ((analyticAt_const.sub analyticAt_fst).mul hqT)
  have hJΩ : J v ∈ Ω := (D.fold_equation v.1 hv.1 (D.morseInverse v) hi.1).2.2.2.1
  have hRatio := (D.ratio_analytic (T v) hTmem).comp (f := T) (x := v) hTa
  have hLs := (hL s (J v) hJΩ).comp (f := J) (x := v) hJa
  have hJac : AnalyticAt ℂ (fun w : ℂ × ℂ => deriv (fun u : ℂ => D.morseInverse (w.1,u)) w.2) v := by
    apply (sndPartial_analytic D.morseInverse v hUa).congr
    filter_upwards [hUa.eventually_analyticAt] with w hw
    exact sndPartial_eq_deriv D.morseInverse w hw
  exact (hRatio.mul hLs).mul hJac

lemma gaussian_transformed_amplitude_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hL : ∀ s z, z ∈ Ω → ‖L s z‖ ≤ C*B^s*(s.factorial:ℝ))
    (hgeo : ∀ Y ∈ D.domain, ∀ u : ℂ, ‖u‖ < 4*D.radius →
      ‖D.morseInverse (Y,u)‖ ≤ 2*‖u‖ ∧
      ‖gaussianNormalizingW D.phase (Y,u)‖ ≤ 2*‖u‖ ∧ ‖D.amplitudeRatio (Y,u)‖ ≤ 2)
    (s : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) (w : ℂ) (hw : ‖w‖ < 2*D.radius) :
    ‖gaussianTransformedAmplitude L D s (Y,w)‖ ≤ (16*C)*B^s*(s.factorial:ℝ) := by
  have hi := D.inverse_equations Y hY w hw
  have hRatio := (hgeo Y hY (D.morseInverse (Y,w)) hi.1).2.2
  have hJΩ := (D.fold_equation Y hY (D.morseInverse (Y,w)) hi.1).2.2.2.1
  have hLs := hL s (gaussianTiltedParameter D.q (Y,D.morseInverse (Y,w))) hJΩ
  have hJac := gaussian_inverse_jacobian_bound p Ω U S Bc Yc ν D
    (fun Y hY u hu => (hgeo Y hY u hu).1) Y hY w hw
  have hCoeff : 0 ≤ C*B^s*(s.factorial:ℝ) := by positivity
  calc
    ‖gaussianTransformedAmplitude L D s (Y,w)‖ =
      (‖D.amplitudeRatio (Y,D.morseInverse (Y,w))‖*
        ‖L s (gaussianTiltedParameter D.q (Y,D.morseInverse (Y,w)))‖)*
          ‖deriv (fun u : ℂ => D.morseInverse (Y,u)) w‖ := by
        simp only [gaussianTransformedAmplitude,gaussianPremorseAmplitude,norm_mul]
    _ ≤ (2*(C*B^s*(s.factorial:ℝ)))*8 :=
      mul_le_mul (mul_le_mul hRatio hLs (norm_nonneg _) (by norm_num)) hJac
        (norm_nonneg _) (mul_nonneg (by norm_num) hCoeff)
    _ = _ := by ring

lemma gaussian_raw_amplitude_norm_bound (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hL : ∀ s z, z ∈ Ω → ‖L s z‖ ≤ C*B^s*(s.factorial:ℝ))
    (hgeo : ∀ Y ∈ D.domain, ∀ u : ℂ, ‖u‖ < 4*D.radius →
      ‖D.morseInverse (Y,u)‖ ≤ 2*‖u‖ ∧
      ‖gaussianNormalizingW D.phase (Y,u)‖ ≤ 2*‖u‖ ∧ ‖D.amplitudeRatio (Y,u)‖ ≤ 2) (s : ℕ) :
    rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal ((16*C)*B^s*(s.factorial:ℝ)) ∧
      rawGaussianAmplitudeNorm L D s < ⊤ := by
  have hb : rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal ((16*C)*B^s*(s.factorial:ℝ)) := by
    refine iSup_le (fun Y => iSup_le (fun hY => iSup_le (fun w => iSup_le (fun hw => ?_))))
    exact ENNReal.ofReal_le_ofReal (gaussian_transformed_amplitude_bound p Ω U S Bc Yc ν D L C B hC hB hL hgeo
      s Y hY w (by simpa only [Metric.mem_ball,dist_zero_right] using hw))
  exact ⟨hb,hb.trans_lt ENNReal.ofReal_lt_top⟩

lemma gaussian_transformed_zero_order_axis (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hL0 : ∀ z ∈ Ω, L 0 z=1) (Y : ℂ) (hY : Y ∈ D.domain) :
    gaussianTransformedAmplitude L D 0 (Y,0)=1 := by
  have hx := D.axis_normalization Y hY
  simp only [gaussianTransformedAmplitude,gaussianPremorseAmplitude,hx.2.2.2.2.2.2.1,
    hx.2.2.2.2.2.2.2.1,hx.2.2.2.2.1,gaussianTiltedParameter,hx.1,mul_one,sub_sub_cancel,
    hL0 Y (D.domain_subset hY)]

end WP.HigherOrder.V5
