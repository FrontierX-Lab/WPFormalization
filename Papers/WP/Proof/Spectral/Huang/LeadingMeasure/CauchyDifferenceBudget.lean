import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchySecondDifference
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Integral.Prod

/-! The exact L¹ majorant of an actual symmetric Cauchy second difference. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem cauchyScaleDensity_eq_pdf (s : ℝ) (hs : 0 ≤ s) :
    cauchyScaleDensity s = cauchyPDFReal 0 ⟨s,hs⟩ := by
  funext x
  unfold cauchyScaleDensity cauchyPDFReal
  change s / (Real.pi * (s^2+x^2)) = Real.pi⁻¹ * s * ((x-0)^2+s^2)⁻¹
  rw [sub_zero, add_comm (x^2) (s^2), div_eq_mul_inv, mul_inv_rev]
  ring

/-- The actual Cauchy density at positive scale is integrable. -/
theorem cauchyScaleDensity_integrable (s : ℝ) (hs : 0 < s) : Integrable (cauchyScaleDensity s) := by
  rw [cauchyScaleDensity_eq_pdf s hs.le]
  exact integrable_cauchyPDFReal 0

/-- Centered second difference of the same three complete real densities. -/
def cauchySecondDifference (s d x : ℝ) : ℝ :=
  cauchyScaleDensity (s+d) x + cauchyScaleDensity (s-d) x - 2*cauchyScaleDensity s x

private theorem curvature_kernel_measurable (s e : ℝ) :
    Measurable (fun p : ℝ × ℝ => cauchyScaleCurvature (s+e*p.1) p.2) := by
  unfold cauchyScaleCurvature
  fun_prop

set_option maxHeartbeats 2000000 in
-- The bound combines the pointwise curvature estimate, Fubini, and the exact integrated weight.
/-- The L¹ estimate of Huang (5.8) on the three true Cauchy densities. -/
theorem cauchy_second_difference_budget (s d : ℝ) (hd : 0 ≤ d) (hs : d < s) :
    Integrable (cauchySecondDifference s d) ∧
      (∫ x : ℝ, |cauchySecondDifference s d x|) ≤ 3*d^2/(2*(s-d)^2) := by
  let Z := Ioc (0:ℝ) d
  let ν : Measure ℝ := volume.restrict Z
  let K := 3/(2*(s-d)^2)
  let D (v x : ℝ) := |cauchyScaleCurvature (s+v) x| + |cauchyScaleCurvature (s-v) x|
  let W (v : ℝ) := ENNReal.ofReal (d-v)
  let E (v x : ℝ) := W v * ENNReal.ofReal (D v x)
  have h₀ : 0 < s := hd.trans_lt hs
  have hI : Integrable (cauchySecondDifference s d) :=
    ((cauchyScaleDensity_integrable (s+d) (by linarith)).add
      (cauchyScaleDensity_integrable (s-d) (sub_pos.mpr hs))).sub
        ((cauchyScaleDensity_integrable s h₀).const_mul 2)
  have hE : Measurable (Function.uncurry E) := by
    have hPlus := curvature_kernel_measurable s 1
    have hMinus := curvature_kernel_measurable s (-1)
    have hm : Measurable (Function.uncurry D) := by
      convert (continuous_abs.measurable.comp hPlus).add
        (continuous_abs.measurable.comp hMinus) using 1
      funext p
      simp only [Function.uncurry,D,Pi.add_apply,Function.comp_apply,one_mul,neg_mul,sub_eq_add_neg]
    exact ((measurable_const.sub measurable_fst).ennreal_ofReal).mul hm.ennreal_ofReal
  have hPoint (x : ℝ) : ENNReal.ofReal |cauchySecondDifference s d x| ≤ ∫⁻ v, E v x ∂ν := by
    let F (v : ℝ) := (d-v)*(cauchyScaleCurvature (s+v) x + cauchyScaleCurvature (s-v) x)
    let G (v : ℝ) := (d-v)*D v x
    have h₁ : ContinuousOn (fun v => cauchyScaleCurvature (s+v) x) (Icc 0 d) := by
      simpa only [one_mul] using continuousOn_curvature s d x hs 1 (by norm_num)
    have h₂ : ContinuousOn (fun v => cauchyScaleCurvature (s-v) x) (Icc 0 d) := by
      simpa only [neg_mul,one_mul,sub_eq_add_neg] using
        continuousOn_curvature s d x hs (-1) (by norm_num)
    have hV : ContinuousOn (fun v : ℝ => d-v) (Icc 0 d) :=
      (continuous_const.sub continuous_id).continuousOn
    have hFc : ContinuousOn F (Icc 0 d) := hV.mul (h₁.add h₂)
    have hGc : ContinuousOn G (Icc 0 d) := hV.mul (h₁.abs.add h₂.abs)
    have hf : Integrable F ν :=
      ((uIcc_of_le hd).symm ▸ hFc : ContinuousOn F (uIcc 0 d)).intervalIntegrable.1
    have hg : Integrable G ν :=
      ((uIcc_of_le hd).symm ▸ hGc : ContinuousOn G (uIcc 0 d)).intervalIntegrable.1
    have hEq : cauchySecondDifference s d x = ∫ v, F v ∂ν := by
      unfold cauchySecondDifference
      rw [cauchy_second_difference_density_identity s d x hd hs, intervalIntegral.integral_of_le hd]
    have hle : |cauchySecondDifference s d x| ≤ ∫ v, G v ∂ν := by
      rw [hEq]
      apply (abs_integral_le_integral_abs (f := F) (μ := ν)).trans
      exact setIntegral_mono_on hf.abs hg measurableSet_Ioc (fun v hv => by
        have hw : 0 ≤ d-v := sub_nonneg.mpr hv.2
        change |(d-v)*_| ≤ (d-v)*_
        rw [abs_mul,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hw)
    apply (ENNReal.ofReal_le_ofReal hle).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal hg]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
      exact ENNReal.ofReal_mul (sub_nonneg.mpr hv.2)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    exact mul_nonneg (sub_nonneg.mpr hv.2) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hSwap : (∫⁻ x : ℝ, ∫⁻ v, E v x ∂ν) = ∫⁻ v, ∫⁻ x : ℝ, E v x ∂volume ∂ν := by
    exact (lintegral_lintegral_swap (μ := ν) (ν := volume) hE.aemeasurable).symm
  have hMajor : ∀ᵐ v ∂ν, (∫⁻ x : ℝ, E v x ∂volume) ≤ W v * ENNReal.ofReal (2*K) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have hminus : 0 < s-v := by linarith only [hs,hv.2]
    have hplus : 0 < s+v := by linarith only [h₀,hv.1]
    obtain ⟨hpi,hpb⟩ := cauchyScaleCurvature_integrable_bound (s+v) hplus
    obtain ⟨hmi,hmb⟩ := cauchyScaleCurvature_integrable_bound (s-v) hminus
    have hKp : 3/(2*(s+v)^2) ≤ K := by unfold K; gcongr; linarith only [hv.1,hd]
    have hKm : 3/(2*(s-v)^2) ≤ K := by unfold K; gcongr; linarith only [hv.2]
    have hInt : (∫ x, D v x) ≤ 2*K := by
      unfold D
      rw [integral_add hpi.abs hmi.abs]
      linarith only [hpb.trans hKp,hmb.trans hKm]
    have hBorel : Measurable (fun x => ENNReal.ofReal (D v x)) := by
      unfold D cauchyScaleCurvature
      fun_prop
    have hN : ∀ x, 0 ≤ D v x := fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hL := ofReal_integral_eq_lintegral_ofReal (μ := (volume : Measure ℝ)) (f := D v)
      (hpi.abs.add hmi.abs) (Filter.Eventually.of_forall hN)
    unfold E
    rw [lintegral_const_mul (W v) hBorel, ← hL]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hInt) _
  have hWeight : (∫⁻ v, W v ∂ν) = ENNReal.ofReal (d^2/2) := by
    have hI : IntervalIntegrable (fun v : ℝ => d-v) volume 0 d :=
      (continuous_const.sub continuous_id).intervalIntegrable _ _
    have hW : (∫ v in 0..d, d-v) = d^2/2 := by
      have hConst : IntervalIntegrable (fun _ : ℝ => d) volume 0 d :=
        continuous_const.intervalIntegrable _ _
      have hId : IntervalIntegrable (fun v : ℝ => v) volume 0 d :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hConst hId, intervalIntegral.integral_const, integral_id]
      simp only [sub_zero,smul_eq_mul,zero_pow (by decide : 2 ≠ 0)]
      ring
    rw [intervalIntegral.integral_of_le hd] at hW
    rw [← hW]
    apply (ofReal_integral_eq_lintegral_ofReal hI.1 ?_).symm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    exact sub_nonneg.mpr hv.2
  refine ⟨hI,?_⟩
  have hBd : ENNReal.ofReal (∫ x, |cauchySecondDifference s d x|) ≤ ENNReal.ofReal (K*d^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ (fun x => abs_nonneg _))]
    calc
      _ ≤ ∫⁻ x : ℝ, ∫⁻ v, E v x ∂ν := lintegral_mono hPoint
      _ = _ := hSwap
      _ ≤ ∫⁻ v, W v * ENNReal.ofReal (2*K) ∂ν := lintegral_mono_ae hMajor
      _ = _ := by
        simp only [mul_comm _ (ENNReal.ofReal (2*K))]
        have hW : Measurable W := (measurable_const.sub measurable_id).ennreal_ofReal
        rw [lintegral_const_mul _ hW,hWeight,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K)]
        congr 1
        ring
  have hB : (∫ x, |cauchySecondDifference s d x|) ≤ K*d^2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K*d^2)).mp hBd
  convert hB using 1
  unfold K
  ring

end WP.V5.Spectral.LeadingMeasure
