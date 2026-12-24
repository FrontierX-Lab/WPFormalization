import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalFrequency
import Papers.WP.Proof.Spectral.Huang.Polynomial.PolynomialOrbitalLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.OriginalFourierPolynomial

/-! The original signed multiplier representation of the orbital leading term in J.6(iv). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory CriticalCountProof ActualMeanCorrection
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierProperties

private theorem test_mul_continuous_integrable {f : ℝ → ℝ} {T B : ℝ}
    (hf : HuangTest f T B) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun x => f x * g x) := by
  let D := Icc (-T) T
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict D) :=
    isFiniteMeasure_restrict.mpr (by dsimp [D]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact D).bddAbove_image hg.norm.continuousOn
  have hI : IntegrableOn (fun x => f x * g x) D := by
    apply Integrable.of_bound (hf.2.2.1.mul hg.measurable).aestronglyMeasurable (B*K)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc : MeasurableSet D)] with x hx
    change ‖f x * g x‖ ≤ B*K
    rw [norm_mul, Real.norm_eq_abs (f x)]
    exact mul_le_mul (hf.2.2.2.2.1 x) (hK ⟨x,hx,rfl⟩) (norm_nonneg _) hf.2.1
  apply ((integrable_indicator_iff (measurableSet_Icc : MeasurableSet D)).2 hI).congr
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hf.2.2.2.2.2 x (lt_of_not_ge (by
      intro h
      exact hx (abs_le.mp h))), zero_mul]

private theorem integral_even_half {f : ℝ → ℝ} (hf : Integrable f) (he : Function.Even f) :
    (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  let F := (Ioi (0:ℝ)).indicator f
  have hF : Integrable F := hf.indicator measurableSet_Ioi
  have hN : Integrable (fun x => F (-x)) := hF.comp_neg
  have hSum (x : ℝ) (hx : x ≠ 0) : F x + F (-x) = f x := by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [show F x = 0 from indicator_of_notMem (not_lt.mpr h.le) _,
        show F (-x) = f (-x) from indicator_of_mem (neg_pos.mpr h) _, he, zero_add]
    · rw [show F x = f x from indicator_of_mem h _,
        show F (-x) = 0 from indicator_of_notMem (not_lt.mpr (neg_nonpos.mpr h.le)) _, add_zero]
  calc
    _ = ∫ x, F x + F (-x) := (integral_congr_ae ((volume : Measure ℝ).ae_ne 0 |>.mono hSum)).symm
    _ = _ := by
      rw [integral_add hF hN, integral_neg_eq_self F volume]
      change (∫ x, (Ioi (0:ℝ)).indicator f x) + (∫ x, (Ioi (0:ℝ)).indicator f x) = _
      rw [integral_indicator measurableSet_Ioi, two_mul]

set_option maxHeartbeats 3000000 in
-- The real readout expands the complex Fourier integrand before taking its integral.
private theorem source_fourier_real_cosine
    (f : ℝ → ℝ) (hf : Integrable f) (r : ℝ) :
    (huangSourceFourierComplex f (r : ℂ)).re = ∫ x, f x * Real.cos (r*x) := by
  let e (x : ℝ) := Complex.exp (-((r:ℂ)*(x:ℂ))*Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hB (x : ℝ) : ‖e x‖ ≤ 1 := by simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hi : Integrable (fun x => (f x : ℂ) * e x) :=
    hf.ofReal.mul_bdd he.aestronglyMeasurable (ae_of_all _ hB)
  have hi' : Integrable (fun x => e x * (f x : ℂ)) := by
    convert hi using 1
    funext x
    exact mul_comm _ _
  change RCLike.re (∫ x, e x * (f x : ℂ)) = _
  rw [← integral_re hi']
  apply integral_congr_ae
  filter_upwards with x
  simp [e, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.exp_re,
    Real.cos_neg, mul_comm]

set_option maxHeartbeats 3000000 in
-- The imaginary endpoint compares the positive and negative exponential integrals.
private theorem source_fourier_imaginary_half
    (f : ℝ → ℝ) {T B : ℝ} (hf : HuangTest f T B) :
    (huangSourceFourierComplex f ((1/2 : ℂ)*Complex.I)).re =
      2 * ∫ x in Ioi 0, f x * Real.cosh (x/2) := by
  let F (x : ℝ) := f x * Real.exp (x/2)
  let N (x : ℝ) := f x * Real.exp (-(x/2))
  have hF : Integrable F := test_mul_continuous_integrable hf (by fun_prop)
  have hN : Integrable N := test_mul_continuous_integrable hf (by fun_prop)
  have hC : Continuous (fun x : ℝ => Real.cosh (x/2)) := by fun_prop
  have hCI := test_mul_continuous_integrable hf hC
  have hE : (∫ x, N x) = ∫ x, F x := by
    rw [← integral_neg_eq_self F volume]
    apply integral_congr_ae
    filter_upwards with x
    change f x * Real.exp (-(x/2)) = f (-x)*Real.exp ((-x)/2)
    rw [hf.2.2.2.1 x, neg_div]
  have hS (x : ℝ) : f x * Real.cosh (x/2) = (1/2:ℝ)*(F x + N x) := by
    rw [Real.cosh_eq]
    dsimp [F,N]
    ring
  have hEq : (huangSourceFourierComplex f ((1/2 : ℂ)*Complex.I)).re = ∫ x, F x := by
    have hExp (x : ℝ) : -((1/2 : ℂ)*Complex.I*(x:ℂ))*Complex.I = ((x/2:ℝ):ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re,Complex.mul_im]
        ring
      · simp [Complex.mul_re,Complex.mul_im]
    unfold huangSourceFourierComplex
    simp_rw [hExp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    change (∫ x, ((Real.exp (x/2) * f x : ℝ):ℂ)).re = _
    have hReal : (∫ x : ℝ, ((Real.exp (x/2) * f x : ℝ):ℂ)) =
        ((∫ x : ℝ, Real.exp (x/2) * f x : ℝ):ℂ) := integral_ofReal
    rw [hReal, Complex.ofReal_re]
    simp only [F,mul_comm]
  rw [hEq, ← integral_even_half hCI (fun x => by rw [hf.2.2.2.1 x, neg_div, Real.cosh_neg])]
  simp_rw [hS, integral_const_mul, integral_add hF hN, hE]
  ring

private theorem actual_bump_source_fourier_eq (b : HuangBump) (z : ℂ) :
    huangSourceFourierComplex (huangBumpConvolution b) z = (traceMovingMultiplier b).f z := by
  unfold huangSourceFourierComplex
  change (∫ x : ℝ, Complex.exp (-(z*(x:ℂ))*Complex.I)*(huangBumpConvolution b x : ℂ)) =
    ∫ x : ℝ, (huangBumpConvolution b x : ℂ)*Complex.exp (-Complex.I*z*(x:ℂ))
  apply integral_congr_ae
  filter_upwards with x
  rw [show -(z*(x:ℂ))*Complex.I = -Complex.I*z*(x:ℂ) by ring, mul_comm]

private theorem original_polynomial_real_readout
    (b : HuangBump) (p : Polynomial ℝ) (hp : p.coeff 0 = 0) (r : ℝ)
    (hi : Integrable (huangPolynomialTest b p)) :
    p.eval (leadingRealMultiplier b r : ℝ) =
      ∫ x, huangPolynomialTest b p x * Real.cos (r*x) := by
  rw [← source_fourier_real_cosine _ hi r, huang_original_polynomial_fourier b p hp,
    actual_bump_source_fourier_eq]
  have hZ : (traceMovingMultiplier b).f (r:ℂ) = ((leadingRealMultiplier b r : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (real_axis (traceMovingMultiplier b) r).1
  rw [hZ]
  change _ = (p.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (leadingRealMultiplier b r : ℝ))).re
  rw [Polynomial.eval₂_at_apply]
  rfl

private theorem original_polynomial_imaginary_readout
    (b : HuangBump) (p : Polynomial ℝ) (hp : p.coeff 0 = 0) {T B : ℝ}
    (hf : HuangTest (huangPolynomialTest b p) T B) :
    p.eval (huangMultiplierA b) =
      2 * ∫ x in Ioi 0, huangPolynomialTest b p x * Real.cosh (x/2) := by
  rw [← source_fourier_imaginary_half _ hf, huang_original_polynomial_fourier b p hp,
    actual_bump_source_fourier_eq]
  rw [show (1/2 : ℂ)*Complex.I = Complex.I*((1/2:ℝ):ℂ) by push_cast; ring,
    imaginary_axis, show (traceMovingMultiplier b).imaginaryValue (1/2) =
      huangMultiplierA b from trace_moving_multiplier_endpoint b]
  change _ = (p.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) (huangMultiplierA b))).re
  rw [Polynomial.eval₂_at_apply]
  rfl

private theorem original_leading_measure_integral_map (b : HuangBump) (p : Polynomial ℝ) :
    (∫ᵛ s, p.eval (s:ℝ) ∂<•originalLeadingMu₀ b) =
      (1/2:ℝ) * ∫ᵛ r, p.eval (leadingRealMultiplier b r : ℝ) ∂<•leadingCauchyMeasure := by
  have hP : Continuous fun x : ℝ => p.eval x := p.continuous
  have hF : Measurable fun s : Icc (0:ℝ) 1 => p.eval (s:ℝ) :=
    hP.measurable.comp measurable_subtype_coe
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hP.norm.continuousOn
  let : IsFiniteMeasure leadingCauchyMeasure.variation :=
    ⟨leading_cauchy_signed_measure_variation_lt.trans_le le_top⟩
  have hI : leadingCauchyMeasure.Integrable (fun r => p.eval (leadingRealMultiplier b r : ℝ)) :=
    Integrable.of_bound (hF.comp (leading_real_multiplier_measurable b)).aestronglyMeasurable K
        (ae_of_all _ fun r => hK ⟨_, (leadingRealMultiplier b r).property, rfl⟩)
  unfold originalLeadingMu₀
  rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul,
    VectorMeasure.integral_map (leading_real_multiplier_measurable b) hF.aestronglyMeasurable hI]

set_option maxHeartbeats 3000000 in
-- The identity combines the polynomial Fourier readouts with the signed Fubini calculation.
/-- Original equation (J.19), including the actual signed measure and strict variation bound. -/
theorem original_huang_leading_mu₀_identity (b : HuangBump) (p : Polynomial ℝ)
    (hp : p.coeff 0 = 0) :
    huangLeadingOrbital (huangPolynomialTest b p) =
      p.eval (huangMultiplierA b) + ∫ᵛ s, p.eval (s:ℝ) ∂<•originalLeadingMu₀ b := by
  obtain ⟨L,hL,hM,hTests⟩ := huang_original_convolution_bounds b
  let M := ⨆ x : ℝ, |huangBumpConvolution b x|
  let T := (p.natDegree:ℝ)*L
  let B := (∑ j ∈ p.support, |p.coeff j|)*M
  let f := huangPolynomialTest b p
  let μ := volume.restrict (Ioi (0:ℝ))
  let d := leadingCauchyDensity
  let C (x r : ℝ) := f x * (d r * Real.cos (r*x))
  have hf : HuangTest f T B := polynomial_test_admissible b L M
    (zero_le_one.trans hL) hM hTests p p.natDegree le_rfl
  have hi : Integrable f := by
    simpa only [mul_one] using
      (test_mul_continuous_integrable (g := fun _ => (1:ℝ)) hf continuous_const)
  have hiμ : Integrable f μ := hi.integrableOn
  have hd := L1.integrable_coeFn d
  have hc : Continuous (fun w : ℝ × ℝ => Real.cos (w.2*w.1)) := by fun_prop
  have hProd : Integrable (Function.uncurry C) (μ.prod volume) := by
    have h := (hiμ.mul_prod hd).mul_bdd hc.aestronglyMeasurable
      (ae_of_all _ fun w : ℝ × ℝ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    change Integrable (fun w : ℝ × ℝ => f w.1 * (d w.2 * Real.cos (w.2*w.1))) (μ.prod volume)
    simpa only [mul_assoc] using h
  have hRead (x : ℝ) : f x*cauchyCosinePairing x d = ∫ r, C x r := by
    unfold cauchyCosinePairing
    change f x * (∫ r, d r * Real.cos (r*x)) = _
    rw [← integral_const_mul]
  have hInt : Integrable (fun x => f x*cauchyCosinePairing x d) μ := by
    simpa only [hRead,Function.uncurry] using hProd.integral_prod_left
  have hRead' (r : ℝ) : (∫ x, C x r ∂μ) = d r * ∫ x, f x * Real.cos (r*x) ∂μ := by
    simp only [C, mul_left_comm _ (d r), integral_const_mul]
  have hSwap : (∫ x, f x*cauchyCosinePairing x d ∂μ) =
      ∫ r, d r * ∫ x, f x*Real.cos (r*x) ∂μ := by
    simp only [hRead, ← hRead']
    exact integral_integral_swap hProd
  have hCos (r : ℝ) : p.eval (leadingRealMultiplier b r : ℝ) =
      2*∫ x, f x*Real.cos (r*x) ∂μ := by
    rw [original_polynomial_real_readout b p hp r hi]
    apply integral_even_half
    · exact test_mul_continuous_integrable hf (by fun_prop)
    · intro x
      change f (-x) * Real.cos (r*(-x)) = f x * Real.cos (r*x)
      rw [hf.2.2.2.1 x,mul_neg,Real.cos_neg]
  have hIm : p.eval (huangMultiplierA b) = 2*∫ x, f x*Real.cosh (x/2) ∂μ :=
    original_polynomial_imaginary_readout b p hp hf
  have hEval : Continuous (fun x : ℝ => p.eval x) := p.continuous
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hEval.norm.continuousOn
  have hBnd (r : ℝ) : ‖p.eval (leadingRealMultiplier b r : ℝ)‖ ≤ K :=
    hK ⟨_, (leadingRealMultiplier b r).property, rfl⟩
  have hMeas : Measurable (fun r => p.eval (leadingRealMultiplier b r : ℝ)) :=
    hEval.measurable.comp (measurable_subtype_coe.comp (leading_real_multiplier_measurable b))
  rw [original_leading_measure_integral_map b p,
    leading_cauchy_measure_integral _ hMeas K hBnd,
    hIm, huang_leading_orbital_frequency f T B hf]
  change (∫ x, f x * (2*Real.cosh (x/2) + ((1/2:ℝ) + cauchyCosinePairing x d)) ∂μ) =
    2*(∫ x, f x*Real.cosh (x/2) ∂μ) + (1/2:ℝ)*((1/2:ℝ)*p.eval (leadingRealMultiplier b 0 : ℝ) +
      ∫ r, d r*p.eval (leadingRealMultiplier b r : ℝ))
  have hiC : Integrable (fun x => f x*Real.cosh (x/2)) μ :=
    (test_mul_continuous_integrable hf (by fun_prop)).integrableOn
  have hSplit (x : ℝ) :
      f x * (2*Real.cosh (x/2)+((1/2:ℝ)+cauchyCosinePairing x d)) =
        2*(f x*Real.cosh (x/2))+((1/2:ℝ)*f x+f x*cauchyCosinePairing x d) := by ring
  simp_rw [hSplit]
  have hSum : Integrable (fun x => (1/2:ℝ)*f x+f x*cauchyCosinePairing x d) μ :=
    (hiμ.const_mul (1/2:ℝ)).add hInt
  rw [integral_add (hiC.const_mul 2) hSum,
    integral_const_mul, integral_add (hiμ.const_mul (1/2:ℝ)) hInt,
    integral_const_mul, hSwap]
  simp_rw [hCos, zero_mul, Real.cos_zero, mul_one]
  have hMul (r : ℝ) : d r * (2*∫ x, f x*Real.cos (r*x) ∂μ) =
      2*(d r * ∫ x, f x*Real.cos (r*x) ∂μ) := by ring
  simp_rw [hMul, integral_const_mul]
  ring

end WP.V5.Spectral.LeadingMeasure
