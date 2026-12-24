import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyVariation

/-! The original symmetric second difference of the Cauchy density. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory

theorem continuousOn_curvature (s d x : ℝ) (hs : d < s)
    (e : ℝ) (he : |e| ≤ 1) :
    ContinuousOn (fun v => cauchyScaleCurvature (s + e*v) x) (Icc 0 d) := by
  have hscale (v : ℝ) (hv : v ∈ Icc 0 d) : 0 < s+e*v := by
    have hov : -1 ≤ e := (abs_le.mp he).1
    have hmul := mul_le_mul_of_nonneg_right hov hv.1
    linarith only [hmul,hv.2,hs]
  unfold cauchyScaleCurvature
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun v hv => by have h := hscale v hv; positivity)

set_option maxHeartbeats 1300000 in
-- The Taylor identity normalizes rational terms from both Cauchy derivatives.
/-- The exact pointwise Taylor identity used to estimate the total variation
of the original centered Cauchy second difference. -/
theorem cauchy_second_difference_density_identity (s d x : ℝ)
    (hd : 0 ≤ d) (hs : d < s) :
    cauchyScaleDensity (s+d) x + cauchyScaleDensity (s-d) x - 2*cauchyScaleDensity s x =
      ∫ v in 0..d, (d-v)*(cauchyScaleCurvature (s+v) x + cauchyScaleCurvature (s-v) x) := by
  let D₀ := fun u => cauchyScaleDensity u x
  let D₁ := fun u => cauchyScaleDerivative u x
  let D₂ := fun u => cauchyScaleCurvature u x
  let f (v : ℝ) := D₀ (s+v) + (d-v)*D₁ (s+v) + (D₀ (s-v) - (d-v)*D₁ (s-v))
  have hDeriv (v : ℝ) (hv : v ∈ uIcc 0 d) :
      HasDerivAt f ((d-v)*(D₂ (s+v)+D₂ (s-v))) v := by
    rw [uIcc_of_le hd] at hv
    have hp : 0 < s+v := by linarith only [hv.1,hd,hs]
    have hm : 0 < s-v := by linarith only [hv.2,hs]
    have hPlus := (hasDerivAt_id v).const_add s
    have hMinus := (hasDerivAt_id v).const_sub s
    have hV := (hasDerivAt_id v).const_sub d
    have h0p := (hasDerivAt_cauchyScaleDensity (s+v) x hp).comp v hPlus
    have h1p := (hasDerivAt_cauchyScaleDerivative (s+v) x hp).comp v hPlus
    have h0m := (hasDerivAt_cauchyScaleDensity (s-v) x hm).comp v hMinus
    have h1m := (hasDerivAt_cauchyScaleDerivative (s-v) x hm).comp v hMinus
    have h := (h0p.add (hV.mul h1p)).add (h0m.sub (hV.mul h1m))
    convert h using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,D₂]
      ring
  have hp : ContinuousOn (fun v => D₂ (s+v)) (uIcc 0 d) := by
    rw [uIcc_of_le hd]
    simpa only [D₂,one_mul] using continuousOn_curvature s d x hs 1 (by norm_num)
  have hm : ContinuousOn (fun v => D₂ (s-v)) (uIcc 0 d) := by
    rw [uIcc_of_le hd]
    simpa only [D₂,neg_mul,one_mul,sub_eq_add_neg] using
      continuousOn_curvature s d x hs (-1) (by norm_num)
  have hc : ContinuousOn (fun v => (d-v)*(D₂ (s+v)+D₂ (s-v))) (uIcc 0 d) :=
    (continuous_const.sub continuous_id).continuousOn.mul (hp.add hm)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hc.intervalIntegrable]
  unfold f D₀ D₁
  simp only [sub_self,zero_mul,add_zero,sub_zero]
  ring

end WP.V5.Spectral.LeadingMeasure
