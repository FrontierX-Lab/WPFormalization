import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.OrbitalMeasureIdentity
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.UnscaledDerivative
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The derivative bound for the original Fourier-polynomial tests in J.6(iii). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory CriticalCountProof ShiftedFourier FiniteCauchy
open ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open DetectorProof

theorem original_polynomial_test_smooth (b : HuangBump) (p : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (huangPolynomialTest b p) := by
  unfold huangPolynomialTest
  refine ContDiff.sum (fun j hj => contDiff_const.mul ?_)
  by_cases hz : j = 0
  · simp [huangConvolutionTest,hz,contDiff_const]
  · exact (actual_convolution_test_smooth_compact b j (Nat.one_le_iff_ne_zero.mpr hz)).2

theorem huang_test_hasCompactSupport {f : ℝ → ℝ} {T B : ℝ} (hf : HuangTest f T B) :
    HasCompactSupport f := by
  have hS : Function.support f ⊆ Icc (-T) T := by
    intro x hx
    apply abs_le.mp
    by_contra! h
    exact hx (hf.2.2.2.2.2 x h)
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (closure_minimal hS isClosed_Icc)

private theorem actual_unscaled_fourier (f : ℝ → ℝ) (z : ℂ) :
    unscaledTransform (fun x => (f x : ℂ)) z = huangSourceFourierComplex f z := by
  unfold unscaledTransform huangSourceFourierComplex
  apply integral_congr_ae
  filter_upwards with x
  rw [show -Complex.I*z*(x:ℂ) = -(z*(x:ℂ))*Complex.I by ring,mul_comm]

private theorem original_bump_complex_readout (b : HuangBump) (r : ℝ) :
    huangSourceFourierComplex (huangBumpConvolution b) (r:ℂ) =
      ((LeadingMeasure.leadingRealMultiplier b r : ℝ):ℂ) := by
  rw [← actual_unscaled_fourier]
  change (traceMovingMultiplier b).f (r:ℂ) = _
  apply Complex.ext
  · rfl
  · exact (real_axis (traceMovingMultiplier b) r).1

private theorem original_poly_real_readout (b : HuangBump) (q : Polynomial ℝ) (r : ℝ) :
    unscaledTransform (fun x => (huangPolynomialTest b (Polynomial.X*q) x : ℂ)) (r:ℂ) =
      (((Polynomial.X*q).eval (LeadingMeasure.leadingRealMultiplier b r : ℝ) : ℝ):ℂ) := by
  rw [actual_unscaled_fourier, huang_original_polynomial_fourier b _ (by simp),
    original_bump_complex_readout]
  exact Polynomial.eval₂_at_apply (p := Polynomial.X*q) (algebraMap ℝ ℂ) _

private theorem real_poly_norm_bound (q : Polynomial ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |q.eval x| ≤ realPolynomialNorm q := by
  have hQ : Continuous fun r : ℝ => q.eval r := q.continuous
  exact le_csSup (isCompact_Icc.bddAbove_image hQ.abs.continuousOn) ⟨x,hx,rfl⟩

private theorem shifted_inversion_zero (g : ℝ → ℂ) (hc : HasCompactSupport g)
    (hs : ContDiff ℝ (⊤ : ℕ∞) g) (u : ℝ) :
    Integrable (fun r : ℝ => unscaledTransform g (r:ℂ)) ∧
      g u = ((1/(2*Real.pi):ℝ):ℂ) *
        ∫ r : ℝ, unscaledTransform g (r:ℂ)*Complex.exp (Complex.I*(r:ℂ)*(u:ℂ)) := by
  simpa only [Complex.ofReal_zero,mul_zero,add_zero,zero_mul,sub_zero] using
    smooth_compact_shifted_inversion g hc hs 0 u

private theorem smooth_derivative (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
  exact (contDiff_infty_iff_deriv.mp hg).2

set_option maxHeartbeats 600000 in
-- Fourier inversion and the derivative norm require several complex-to-real rewrites.
/-- The actual real frequency envelope has finite first moment. -/
theorem original_real_frequency_moment_integrable (b : HuangBump) :
    Integrable (fun r : ℝ => |r| * (LeadingMeasure.leadingRealMultiplier b r : ℝ)) := by
  let h := huangBumpConvolution b
  let g (x : ℝ) := (h x : ℂ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp
      (real_convolution_smooth b.compact_support b.smooth b.smooth.continuous)
  have hc : HasCompactSupport g :=
    (bump_convolution_compact b).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hgd := smooth_derivative g hg
  have hI : Integrable (deriv g) := hgd.continuous.integrable_of_hasCompactSupport hc.deriv
  have hD := (shifted_inversion_zero (deriv g) hc.deriv hgd 0).1.norm
  apply hD.congr
  filter_upwards with r
  rw [unscaled_fourier_deriv g hi (hg.differentiable (by simp)) hI r,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  change |r| * ‖unscaledTransform (fun x => (huangBumpConvolution b x : ℂ)) (r:ℂ)‖ = _
  rw [actual_unscaled_fourier,original_bump_complex_readout,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (LeadingMeasure.leadingRealMultiplier b r).property.1]

set_option maxHeartbeats 600000 in
-- The norm bound elaborates differentiated inversion and its integral comparison.
/-- Differentiated genuine Fourier inversion with precisely the real quotient norm. -/
theorem original_polynomial_deriv_uniform_bound (b : HuangBump) (q : Polynomial ℝ) (u : ℝ) :
    |deriv (huangPolynomialTest b (Polynomial.X*q)) u| ≤
      ((1/(2*Real.pi)) * ∫ r : ℝ, |r| * (LeadingMeasure.leadingRealMultiplier b r : ℝ)) *
        realPolynomialNorm q := by
  let f := huangPolynomialTest b (Polynomial.X*q)
  let g (x : ℝ) := (f x : ℂ)
  let C := 1/(2*Real.pi)
  let E (r : ℝ) := |r| * (LeadingMeasure.leadingRealMultiplier b r : ℝ)
  let N := realPolynomialNorm q
  obtain ⟨L,hL,hM,hT⟩ := huang_original_convolution_bounds b
  let M := ⨆ x : ℝ, |huangBumpConvolution b x|
  let Q := (Polynomial.X*q).natDegree
  have hTest :=
    polynomial_test_admissible b L M (zero_le_one.trans hL) hM hT (Polynomial.X*q) Q le_rfl
  have hfc : HasCompactSupport f := huang_test_hasCompactSupport hTest
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b (Polynomial.X*q)
  have hgc : HasCompactSupport g := hfc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hfs
  have hgd := smooth_derivative g hgs
  have hi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hd : Integrable (deriv g) := hgd.continuous.integrable_of_hasCompactSupport hgc.deriv
  obtain ⟨ht,hinv⟩ := shifted_inversion_zero (deriv g) hgc.deriv hgd u
  have hNB (r : ℝ) : ‖unscaledTransform (deriv g) (r:ℂ)‖ ≤ N * E r := by
    rw [unscaled_fourier_deriv g hi (hgs.differentiable (by simp)) hd r,norm_mul,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    change |r| * ‖unscaledTransform
      (fun x => (huangPolynomialTest b (Polynomial.X*q) x : ℂ)) (r:ℂ)‖ ≤ _
    rw [original_poly_real_readout b q,Complex.norm_real,Real.norm_eq_abs,
      Polynomial.eval_mul,Polynomial.eval_X,abs_mul,
      abs_of_nonneg (LeadingMeasure.leadingRealMultiplier b r).property.1]
    unfold E N
    calc
      _ ≤ |r| * ((LeadingMeasure.leadingRealMultiplier b r : ℝ) * realPolynomialNorm q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (real_poly_norm_bound q (LeadingMeasure.leadingRealMultiplier b r).property)
            (LeadingMeasure.leadingRealMultiplier b r).property.1) (abs_nonneg _)
      _ = _ := by ring
  have hMain : ‖deriv g u‖ ≤ C * ∫ r : ℝ, ‖unscaledTransform (deriv g) (r:ℂ)‖ := by
    rw [hinv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_integral_le_integral_norm _).trans ?_
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with r
    rw [norm_mul,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hc : 0 ≤ C := by unfold C; positivity
  have hE := original_real_frequency_moment_integrable b
  have hB := integral_mono ht.norm (hE.const_mul N) hNB
  have hNorm : ‖deriv g u‖ = |deriv f u| := by
    have hfg := ((hfs.differentiable (by simp)).differentiableAt (x := u)).hasDerivAt.ofReal_comp
    rw [show deriv g u = ((deriv f u : ℝ):ℂ) from hfg.deriv, Complex.norm_real,Real.norm_eq_abs]
  change |deriv f u| ≤ (C * ∫ r : ℝ, E r) * N
  rw [← hNorm]
  calc
    _ ≤ C * ∫ r : ℝ, ‖unscaledTransform (deriv g) (r:ℂ)‖ := hMain
    _ ≤ C * ∫ r : ℝ, N * E r := mul_le_mul_of_nonneg_left hB hc
    _ = _ := by rw [integral_const_mul]; ring


set_option maxHeartbeats 600000 in
-- The doubled derivative applies Fourier inversion and norm identities twice.
/-- The second moment needed at the Abel kernel origin is finite on the
actual real multiplier. -/
theorem original_real_frequency_second_moment_integrable (b : HuangBump) :
    Integrable (fun r : ℝ => |r|^2 * (LeadingMeasure.leadingRealMultiplier b r : ℝ)) := by
  let h := huangBumpConvolution b
  let g (x : ℝ) := (h x : ℂ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp
      (real_convolution_smooth b.compact_support b.smooth b.smooth.continuous)
  have hc : HasCompactSupport g :=
    (bump_convolution_compact b).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hD := smooth_derivative g hg
  have hDD := smooth_derivative (deriv g) hD
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hiD : Integrable (deriv g) := hD.continuous.integrable_of_hasCompactSupport hc.deriv
  have hiDD : Integrable (deriv (deriv g)) :=
    hDD.continuous.integrable_of_hasCompactSupport hc.deriv.deriv
  have h := (shifted_inversion_zero (deriv (deriv g)) hc.deriv.deriv hDD 0).1.norm
  apply h.congr
  filter_upwards with r
  rw [unscaled_fourier_deriv (deriv g) hiD (hD.differentiable (by simp)) hiDD r,
    unscaled_fourier_deriv g hi (hg.differentiable (by simp)) hiD r]
  simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  change |r| * (|r| * ‖unscaledTransform (fun x => (huangBumpConvolution b x:ℂ)) (r:ℂ)‖) = _
  rw [actual_unscaled_fourier,original_bump_complex_readout,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (LeadingMeasure.leadingRealMultiplier b r).property.1]
  ring

set_option maxHeartbeats 600000 in
-- The sharp origin bound combines cancellation, inversion and integral comparison.
/-- The original even test loses one power of the frequency at the origin.
This removes the apparent singularity of the Abel identity term. -/
theorem original_polynomial_deriv_linear_bound (b : HuangBump) (q : Polynomial ℝ) (u : ℝ) :
    |deriv (huangPolynomialTest b (Polynomial.X*q)) u| ≤
      ((1/(2*Real.pi)) * ∫ r : ℝ, |r|^2 * (LeadingMeasure.leadingRealMultiplier b r : ℝ)) *
        realPolynomialNorm q * |u| := by
  let f := huangPolynomialTest b (Polynomial.X*q)
  let g (x : ℝ) := (f x : ℂ)
  let C := 1/(2*Real.pi)
  let E (r : ℝ) := |r|^2 * (LeadingMeasure.leadingRealMultiplier b r : ℝ)
  let N := realPolynomialNorm q
  let U (r : ℝ) := unscaledTransform (deriv g) (r:ℂ)
  let e (r : ℝ) := Complex.exp (Complex.I*(r:ℂ)*(u:ℂ))
  obtain ⟨L,hL,hM,hT⟩ := huang_original_convolution_bounds b
  let M := ⨆ x : ℝ, |huangBumpConvolution b x|
  let Q := (Polynomial.X*q).natDegree
  have hTest :=
    polynomial_test_admissible b L M (zero_le_one.trans hL) hM hT (Polynomial.X*q) Q le_rfl
  have hfc : HasCompactSupport f := huang_test_hasCompactSupport hTest
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b (Polynomial.X*q)
  have hgc : HasCompactSupport g := hfc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hfs
  have hgd := smooth_derivative g hgs
  have hi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hd : Integrable (deriv g) := hgd.continuous.integrable_of_hasCompactSupport hgc.deriv
  have hDer (v : ℝ) : deriv g v = ((deriv f v : ℝ) : ℂ) :=
    ((hfs.differentiable (by simp)).differentiableAt (x:=v)).hasDerivAt.ofReal_comp.deriv
  have hDer0 : deriv f 0 = 0 := by
    have hv : HasDerivAt f (deriv f 0) (-(0:ℝ)) := by
      simpa only [neg_zero] using
        ((hfs.differentiable (by simp)).differentiableAt (x:=0)).hasDerivAt
    have hh := (hv.comp 0 (hasDerivAt_id (0:ℝ)).neg).deriv
    change deriv (fun x : ℝ => f (-x)) 0 = deriv f 0 * (-1) at hh
    have he : (fun x : ℝ => f (-x)) = f := funext hTest.2.2.2.1
    rw [he] at hh
    linarith only [hh]
  have hgz : deriv g 0 = 0 := by rw [hDer,hDer0,Complex.ofReal_zero]
  obtain ⟨hU,hu⟩ := shifted_inversion_zero (deriv g) hgc.deriv hgd u
  have hz := (shifted_inversion_zero (deriv g) hgc.deriv hgd 0).2
  change deriv g u = (C:ℂ) * ∫ r, U r * e r at hu
  have hz' : (C:ℂ)*(∫ r, U r) = 0 := by
    rw [hgz] at hz
    simpa [C,U] using hz.symm
  have hCont : Continuous e := by unfold e; fun_prop
  have hNorm (r : ℝ) : ‖e r‖ = 1 := by
    unfold e
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hiE : Integrable (fun r => U r*e r) :=
    hU.mul_bdd hCont.aestronglyMeasurable (ae_of_all _ fun r => (hNorm r).le)
  have hEq : deriv g u = (C:ℂ) * ∫ r, U r * (e r-1) := by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hiE hU,mul_sub,hz',sub_zero]
    exact hu
  have hB (r : ℝ) : ‖U r * (e r-1)‖ ≤ N*|u| *E r := by
    let s := LeadingMeasure.leadingRealMultiplier b r
    have hNormU : ‖U r‖ ≤ |r| * ((s:ℝ)*N) := by
      unfold U
      rw [unscaled_fourier_deriv g hi (hgs.differentiable (by simp)) hd r,norm_mul,norm_mul,
        Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      change |r| * ‖unscaledTransform
        (fun x => (huangPolynomialTest b (Polynomial.X*q) x:ℂ)) (r:ℂ)‖ ≤ _
      rw [original_poly_real_readout,Complex.norm_real,Real.norm_eq_abs,
        Polynomial.eval_mul,Polynomial.eval_X,abs_mul,abs_of_nonneg s.property.1]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (real_poly_norm_bound q s.property) s.property.1) (abs_nonneg _)
    have he : ‖e r - 1‖ ≤ |r| *|u| := by
      unfold e
      rw [show Complex.I*(r:ℂ)*(u:ℂ) = Complex.I*((r*u:ℝ):ℂ) by push_cast; ring]
      simpa only [Real.norm_eq_abs,abs_mul] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=r*u))
    rw [norm_mul]
    exact (mul_le_mul hNormU he (norm_nonneg _) ((norm_nonneg _).trans hNormU)).trans_eq
      (by unfold E s; ring)
  have hP : 0 ≤ C := by unfold C; positivity
  have hiProduct : Integrable (fun r => U r * (e r-1)) := by
    simp_rw [mul_sub,mul_one]
    exact hiE.sub hU
  have hiMoment := original_real_frequency_second_moment_integrable b
  have hInt := integral_mono hiProduct.norm (hiMoment.const_mul (N*|u|)) hB
  change |deriv f u| ≤ (C * ∫ r, E r)*N*|u|
  rw [← Real.norm_eq_abs,← Complex.norm_real,← hDer,hEq,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
  calc
    _ ≤ C * ∫ r, ‖U r * (e r-1)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hP
    _ ≤ C * ∫ r, N*|u| *E r := mul_le_mul_of_nonneg_left hInt hP
    _ = _ := by rw [integral_const_mul]; ring


set_option maxHeartbeats 600000 in
-- The sine inversion expands the Fourier integral into real and imaginary components.
/-- Differentiated real Fourier inversion in the v5 normalization on the
actual zero-constant polynomial test. -/
theorem original_polynomial_deriv_sine_inversion (b : HuangBump) (q : Polynomial ℝ) (u : ℝ) :
    deriv (huangPolynomialTest b (Polynomial.X*q)) u =
      -(1/(2*Real.pi)) * ∫ r : ℝ,
        r*Real.sin (r*u)*(Polynomial.X*q).eval (LeadingMeasure.leadingRealMultiplier b r : ℝ) := by
  let f := huangPolynomialTest b (Polynomial.X*q)
  let g (x : ℝ) := (f x:ℂ)
  let U (r : ℝ) := unscaledTransform (deriv g) (r:ℂ)
  let e (r : ℝ) := Complex.exp (Complex.I*(r:ℂ)*(u:ℂ))
  let C : ℝ := 1/(2*Real.pi)
  obtain ⟨L,hL,hM,hT⟩ := huang_original_convolution_bounds b
  let M := ⨆ x : ℝ, |huangBumpConvolution b x|
  let Q := (Polynomial.X*q).natDegree
  have hTest :=
    polynomial_test_admissible b L M (zero_le_one.trans hL) hM hT (Polynomial.X*q) Q le_rfl
  have hfc : HasCompactSupport f := huang_test_hasCompactSupport hTest
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := original_polynomial_test_smooth b (Polynomial.X*q)
  have hgc : HasCompactSupport g := hfc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hfs
  have hgd := smooth_derivative g hgs
  have hi : Integrable g := hgs.continuous.integrable_of_hasCompactSupport hgc
  have hd : Integrable (deriv g) := hgd.continuous.integrable_of_hasCompactSupport hgc.deriv
  obtain ⟨hU,hInv⟩ := shifted_inversion_zero (deriv g) hgc.deriv hgd u
  have hD : deriv g u = ((deriv f u : ℝ) : ℂ) :=
    ((hfs.differentiable (by simp)).differentiableAt (x:=u)).hasDerivAt.ofReal_comp.deriv
  have hC : Continuous e := by unfold e; fun_prop
  have hNe (r : ℝ) : ‖e r‖ ≤ 1 := by
    unfold e
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hUE : Integrable (fun r => U r*e r) :=
    hU.mul_bdd hC.aestronglyMeasurable (ae_of_all _ hNe)
  have h := congrArg Complex.re hInv
  rw [hD, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h
  change deriv f u = C * RCLike.re (∫ r, U r*e r) at h
  rw [← integral_re hUE] at h
  have hS (r : ℝ) : RCLike.re (U r * e r) =
      -(r*Real.sin (r*u)*(Polynomial.X*q).eval
        (LeadingMeasure.leadingRealMultiplier b r : ℝ)) := by
    unfold U
    rw [unscaled_fourier_deriv g hi (hgs.differentiable (by simp)) hd r]
    have hT : unscaledTransform g (r:ℂ) =
        (((Polynomial.X*q).eval (LeadingMeasure.leadingRealMultiplier b r : ℝ):ℝ):ℂ) :=
      original_poly_real_readout b q r
    rw [hT]
    unfold e
    simp [RCLike.re_to_complex,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]; ring
  simp_rw [hS, integral_neg] at h
  simpa only [C, mul_neg, neg_mul] using h

end WP.V5.Spectral.ActualTraceDeterministic
