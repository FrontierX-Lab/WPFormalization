import Papers.WP.Proof.Spectral.RegularizedHeatSource.DigammaParabolicIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The positive cosine-difference representation of digamma integrates
against the literal Fourier test with the physical inverse normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Stage1.RegularizedHeat

/-- The exact quadratic bound at the removable cosine-difference seam. -/
theorem parabolic_one_sub_cos_le (x : ℝ) : 1-Real.cos x≤ x^2/2 := by
  have h : 1-Real.cos x=2*Real.sin (x/2)^2 := by
    conv_lhs => rw [show x=2*(x/2) by ring,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  rw [h]
  nlinarith [sq_le_sq.mpr (Real.abs_sin_le_abs (x:=x/2))]

/-- A quadratic numerator against the parabolic exponential weight is
integrable at both endpoints of the actual positive ray. -/
theorem integrable_parabolic_quadratic_weight :
    IntegrableOn (fun t : ℝ => t^2/(Real.exp t-1)) (Ioi 0) := by
  let f (t : ℝ) := t^2/(Real.exp t-1)
  have hm : Measurable f := (continuous_id.pow 2).measurable.div
    (Real.continuous_exp.sub continuous_const).measurable
  have hPos (t : ℝ) (ht : 0<t) : 0<Real.exp t-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  change IntegrableOn f (Ioi (0:ℝ))
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),integrableOn_union]
  constructor
  · have hId : IntegrableOn (fun t : ℝ => t) (Icc 0 1) (volume : Measure ℝ) :=
      continuous_id.continuousOn.integrableOn_compact isCompact_Icc
    apply (hId.mono_set Ioc_subset_Icc_self).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h : t≤Real.exp t-1 := by linarith only [Real.add_one_le_exp t]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hPos t ht.1).le)]
    exact (div_le_iff₀ (hPos t ht.1)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h ht.1.le])
  · have hTail : IntegrableOn (fun t : ℝ => t^2*Real.exp (-t)) (Ioi 0) := by
      simpa only [Real.rpow_one,Real.rpow_two] using
        (integrableOn_rpow_mul_exp_neg_rpow (s:=2) (p:=1) (by norm_num) (by norm_num))
    have hT : IntegrableOn (fun t : ℝ => 2*(t^2*Real.exp (-t))) (Ioi 0) := hTail.const_mul 2
    apply (hT.mono_set (Ioi_subset_Ioi (zero_le_one : (0:ℝ)≤1))).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1<t at ht
    have hp : 0<t := zero_lt_one.trans ht
    have hE : 2≤Real.exp t := by linarith only [Real.add_one_le_exp t,ht]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hPos t hp).le),Real.exp_neg]
    apply (div_le_iff₀ (hPos t hp)).mpr
    have hQ : (1:ℝ)≤2*((Real.exp t-1)/Real.exp t) := by
      rw [←mul_div_assoc]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith only [hE])
    calc
      _ ≤ t^2*(2*((Real.exp t-1)/Real.exp t)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (sq_nonneg t)
      _ = _ := by ring

/-- Sufficient hypotheses are the ordinary Fourier inversion and its
second absolute moment, which hold for the original smooth compact tests. -/
theorem parabolic_cosine_fourier_interchange
    (f H : ℝ→ℝ) (hH : Integrable H) (hH₂ : Integrable (fun r => ‖H r‖*r^2))
    (hInv : ∀ t : ℝ, (∫ r : ℝ,H r*Real.cos (r*t))=2*Real.pi*f t) :
    Integrable (fun r : ℝ => H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+
      Real.eulerMascheroniConstant)) ∧
    IntegrableOn (fun t : ℝ => (f 0-f t)/(Real.exp t-1)) (Ioi 0) ∧
    (∫ r : ℝ, H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.eulerMascheroniConstant)) =
      2*Real.pi*∫ t in Ioi (0:ℝ), (f 0-f t)/(Real.exp t-1) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let P (r t : ℝ) := H r*((1-Real.cos (r*t))/(Real.exp t-1))
  have hMeas : AEStronglyMeasurable (Function.uncurry P) ((volume : Measure ℝ).prod μ) := by
    apply (hH.aestronglyMeasurable.comp_fst).mul
    apply Measurable.aestronglyMeasurable
    exact (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd))).div
      ((Real.continuous_exp.measurable.comp measurable_snd).sub measurable_const)
  have hProd : Integrable (Function.uncurry P) ((volume : Measure ℝ).prod μ) := by
    apply (hH₂.mul_prod (integrable_parabolic_quadratic_weight.div_const 2)).mono' hMeas
    have hPos : ∀ᵐ p : ℝ×ℝ ∂(volume : Measure ℝ).prod μ, p.2∈Ioi (0:ℝ) :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := μ)).ae
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hPos] with p hp
    have he : 0<Real.exp p.2-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
    rw [Function.uncurry_apply_pair,norm_mul,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) he.le)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ (p.1*p.2)^2/2/(Real.exp p.2-1) :=
        div_le_div_of_nonneg_right (parabolic_one_sub_cos_le _) he.le
      _ = p.1^2*(p.2^2/(Real.exp p.2-1)/2) := by ring
  have hRead (r : ℝ) : (∫ t,P r t ∂μ)=H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+
      Real.eulerMascheroniConstant) := by
    rw [show P r=(fun t => H r*((1-Real.cos (r*t))/(Real.exp t-1))) from rfl,integral_const_mul]
    exact congrArg (fun y => H r*y) (original_digamma_parabolic_integral r).2
  have hRight (t : ℝ) : (∫ r,P r t)=2*Real.pi*((f 0-f t)/(Real.exp t-1)) := by
    have hCos : Integrable (fun r : ℝ => H r*Real.cos (r*t)) := by
      apply hH.norm.mono' (hH.aestronglyMeasurable.mul (by fun_prop))
      exact ae_of_all _ fun r => by
        change ‖H r*Real.cos (r*t)‖≤‖H r‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have hZero : (∫ r : ℝ,H r)=2*Real.pi*f 0 := by simpa using hInv 0
    have hI : (∫ r : ℝ,P r t)=((∫ r : ℝ,H r)-(∫ r : ℝ,H r*Real.cos (r*t)))/(Real.exp t-1) := by
      simp_rw [P,←mul_div_assoc,mul_sub,mul_one]
      rw [integral_div,integral_sub hH hCos]
    rw [hI,hZero,hInv t]
    ring
  have hFub : IntegrableOn (fun t : ℝ => (f 0-f t)/(Real.exp t-1)) (Ioi (0:ℝ)) := by
    have h := hProd.integral_prod_right.congr (ae_of_all μ hRight)
    have h' := h.div_const (2*Real.pi)
    refine h'.congr (ae_of_all μ fun t => ?_)
    change (2*Real.pi*((f 0-f t)/(Real.exp t-1)))/(2*Real.pi)=_
    exact mul_div_cancel_left₀ _ (by positivity)
  refine ⟨hProd.integral_prod_left.congr (ae_of_all _ hRead),hFub,?_⟩
  simp_rw [←hRead]
  rw [integral_integral_swap hProd]
  simp_rw [hRight]
  rw [integral_const_mul]

end WP.V5.Stage1.RegularizedHeat
