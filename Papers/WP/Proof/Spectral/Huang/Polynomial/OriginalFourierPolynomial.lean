import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Mathlib.Analysis.Fourier.Convolution

/-! The convolution polynomial in Definition J.1 uses the Fourier
normalization of Huang's trace. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
-- The finite convolution-power proofs repeatedly unfold the original test.
set_option linter.style.setOption false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.CriticalCountProof

open MeasureTheory Real Polynomial ContinuousLinearMap
open scoped FourierTransform Convolution

/-- Fourier transform with the convention exp(-iru) in Definition J.1. -/
def huangSourceFourier (f : ℝ → ℝ) (r : ℝ) : ℂ :=
  𝓕 (fun x => (f x:ℂ)) (r/(2*Real.pi))

theorem huangSourceFourier_eq_integral (f : ℝ → ℝ) (r : ℝ) :
    huangSourceFourier f r = ∫ x : ℝ, Complex.exp (((-r*x:ℝ):ℂ)*Complex.I)*(f x:ℂ) := by
  unfold huangSourceFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2*Real.pi*x*(r/(2*Real.pi)) = -r*x by field_simp [Real.pi_ne_zero]]
  rfl

private theorem sourceFourier_realConvolution {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (r : ℝ) :
    huangSourceFourier (realConvolution f g) r =
      huangSourceFourier f r*huangSourceFourier g r := by
  have h : (fun x => (realConvolution f g x:ℂ)) =
      ((fun x => (f x:ℂ)) ⋆[mul ℂ ℂ] (fun x => (g x:ℂ))) := by
    funext x
    change ((∫ t, f t*g (x-t):ℝ):ℂ) = ∫ t, (f t:ℂ)*(g (x-t):ℂ)
    simp_rw [← Complex.ofReal_mul]
    exact integral_ofReal.symm
  unfold huangSourceFourier
  rw [h]
  exact Real.fourier_mul_convolution_eq hf.ofReal hg.ofReal _

/-- The same Fourier normalization on the full complex spectral plane. -/
def huangSourceFourierComplex (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(z * (x : ℂ)) * Complex.I) * (f x : ℂ)

private def exponentialTilt (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (τ * x) * f x

private theorem huangSourceFourierComplex_eq_tilted (f : ℝ → ℝ) (z : ℂ) :
    huangSourceFourierComplex f z = huangSourceFourier (exponentialTilt z.im f) z.re := by
  rw [huangSourceFourierComplex, huangSourceFourier_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  have hz : -(z * (x : ℂ)) * Complex.I =
      ((-z.re * x : ℝ) : ℂ) * Complex.I + ((z.im * x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hz, Complex.exp_add]
  simp only [exponentialTilt, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]

private theorem continuous_exponentialTilt {f : ℝ → ℝ} (hf : Continuous f) (τ : ℝ) :
    Continuous (exponentialTilt τ f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf

private theorem hasCompactSupport_exponentialTilt {f : ℝ → ℝ}
    (hf : HasCompactSupport f) (τ : ℝ) : HasCompactSupport (exponentialTilt τ f) :=
  hf.mul_left (f := fun x => Real.exp (τ * x))

private theorem exponentialTilt_convolution (τ : ℝ) (f g : ℝ → ℝ) :
    exponentialTilt τ (realConvolution f g) =
      realConvolution (exponentialTilt τ f) (exponentialTilt τ g) := by
  funext x
  change Real.exp (τ * x) * (∫ t, f t * g (x-t)) =
    ∫ t, (Real.exp (τ * t) * f t) * (Real.exp (τ * (x-t)) * g (x-t))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show τ*x = τ*t+τ*(x-t) by ring, Real.exp_add]
  ring

private theorem sourceFourierComplex_realConvolution {f g : ℝ → ℝ}
    (hf : Continuous f) (hfS : HasCompactSupport f)
    (hg : Continuous g) (hgS : HasCompactSupport g) (z : ℂ) :
    huangSourceFourierComplex (realConvolution f g) z =
      huangSourceFourierComplex f z * huangSourceFourierComplex g z := by
  simp only [huangSourceFourierComplex_eq_tilted, exponentialTilt_convolution]
  exact sourceFourier_realConvolution
    ((continuous_exponentialTilt hf z.im).integrable_of_hasCompactSupport
      (hasCompactSupport_exponentialTilt hfS z.im))
    ((continuous_exponentialTilt hg z.im).integrable_of_hasCompactSupport
      (hasCompactSupport_exponentialTilt hgS z.im)) z.re

/-- The imaginary-axis value is the same real cosh multiplier used by
Huang's spectral cutoff, including the endpoint defining `a`. -/
theorem huang_original_fourier_imaginary (b : HuangBump) (τ : ℝ) :
    huangSourceFourierComplex (huangBumpConvolution b) ((τ : ℂ) * Complex.I) =
      ((∫ x : ℝ, huangBumpConvolution b x * Real.cosh (τ * x) : ℝ) : ℂ) := by
  let h := huangBumpConvolution b
  let plus : ℝ → ℝ := exponentialTilt τ h
  let minus : ℝ → ℝ := exponentialTilt (-τ) h
  have hP : Integrable plus :=
    (continuous_exponentialTilt (bump_convolution_continuous b) τ).integrable_of_hasCompactSupport
      (hasCompactSupport_exponentialTilt (bump_convolution_compact b) τ)
  have hM : Integrable minus :=
    (continuous_exponentialTilt (bump_convolution_continuous b)
      (-τ)).integrable_of_hasCompactSupport
      (hasCompactSupport_exponentialTilt (bump_convolution_compact b) (-τ))
  have hEven : (∫ x, minus x) = ∫ x, plus x := by
    rw [← integral_neg_eq_self minus]
    apply integral_congr_ae
    filter_upwards with x
    change Real.exp ((-τ)*(-x)) * h (-x) = Real.exp (τ*x) * h x
    have hx : h (-x)=h x := bump_convolution_even b x
    rw [show (-τ)*(-x)=τ*x by ring, hx]
  have hCosh : (∫ x, h x * Real.cosh (τ*x)) = ∫ x, plus x := by
    calc
      _ = ∫ x, (1/2:ℝ) * (plus x + minus x) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [Real.cosh_eq,plus,minus,exponentialTilt,neg_mul]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add hP hM, hEven]
        ring
  rw [huangSourceFourierComplex_eq_tilted,huangSourceFourier_eq_integral]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,add_zero,sub_zero,neg_zero,
    Complex.ofReal_zero,Complex.exp_zero,one_mul]
  change (∫ x, (plus x : ℂ)) = ((∫ x, h x * Real.cosh (τ*x) : ℝ) : ℂ)
  calc
    _ = ((∫ x, plus x : ℝ) : ℂ) := integral_ofReal
    _ = _ := congrArg Complex.ofReal hCosh.symm

/-- The convolution powers have the exact original supremum bound. -/
theorem huang_original_convolution_bounds (b : HuangBump) :
    ∃ L : ℝ, 1 ≤ L ∧ 0 ≤ (⨆ x : ℝ, |huangBumpConvolution b x|) ∧
      ∀ j : ℕ, 1 ≤ j →
        HuangTest (huangConvolutionTest b j) ((j : ℝ) * L)
          (⨆ x : ℝ, |huangBumpConvolution b x|) := by
  obtain ⟨L,B,hL,_,_,h⟩ := actual_bump_tests b
  have hOne : huangConvolutionTest b 1 = huangBumpConvolution b := by
    simp [huangConvolutionTest,huangPositiveConvolutionPower_zero]
  have ht := h 1 le_rfl
  rw [hOne, Nat.cast_one, one_mul] at ht
  let M := ⨆ x : ℝ, |huangBumpConvolution b x|
  have hb : BddAbove (Set.range fun x : ℝ => |huangBumpConvolution b x|) :=
    ⟨B, by rintro _ ⟨x,rfl⟩; exact ht.2.2.2.2.1 x⟩
  have hM (x : ℝ) : |huangBumpConvolution b x| ≤ M := le_ciSup hb x
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have powers := positive_convolution_power_properties (huangBumpConvolution b) L M
    (bump_convolution_continuous b) (bump_convolution_compact b) (bump_convolution_even b)
    (bump_convolution_nonneg b) (bump_convolution_integral_one b) hM₀ hM ht.2.2.2.2.2
  refine ⟨L,hL,hM₀,?_⟩
  intro j hj
  have hj₀ : j ≠ 0 := by omega
  have hIndex : j-1+1 = j := by omega
  obtain ⟨hc,_,he,hb,hs⟩ := powers (j-1)
  simp only [huangConvolutionTest, ite_eq_right hj₀]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hL), hM₀, hc.measurable, he, hb,
    by simpa only [hIndex] using hs⟩

private theorem actual_convolution_power_properties (b : HuangBump) (j : ℕ) :
    Continuous (huangPositiveConvolutionPower (huangBumpConvolution b) j) ∧
      HasCompactSupport (huangPositiveConvolutionPower (huangBumpConvolution b) j) := by
  obtain ⟨L,B,_,hB,_,ht⟩ := actual_bump_tests b
  have hOne : huangConvolutionTest b 1 = huangBumpConvolution b := by
    simp [huangConvolutionTest,huangPositiveConvolutionPower_zero]
  have hTest := ht 1 le_rfl
  rw [hOne, Nat.cast_one,one_mul] at hTest
  obtain ⟨hC,hS,_,_,_⟩ := positive_convolution_power_properties (huangBumpConvolution b) L B
    (bump_convolution_continuous b) (bump_convolution_compact b) (bump_convolution_even b)
    (bump_convolution_nonneg b) (bump_convolution_integral_one b)
    hB hTest.2.2.2.2.1 hTest.2.2.2.2.2 j
  exact ⟨hC,hS⟩

private theorem actual_convolution_power_fourier (b : HuangBump) (z : ℂ) (j : ℕ) :
    huangSourceFourierComplex (huangPositiveConvolutionPower (huangBumpConvolution b) j) z =
      (huangSourceFourierComplex (huangBumpConvolution b) z)^(j+1) := by
  induction j with
  | zero => rw [huangPositiveConvolutionPower_zero,Nat.zero_add,pow_one]
  | succ j h =>
    have hp := actual_convolution_power_properties b j
    rw [huangPositiveConvolutionPower_succ]
    change huangSourceFourierComplex (realConvolution (huangBumpConvolution b)
      (huangPositiveConvolutionPower (huangBumpConvolution b) j)) z = _
    rw [sourceFourierComplex_realConvolution (bump_convolution_continuous b)
      (bump_convolution_compact b) hp.1 hp.2,h]
    simp only [pow_succ']

/-- Exact Fourier multiplier for the finite convolution polynomial on the
complex spectral plane, including the original imaginary arguments. -/
theorem huang_original_polynomial_fourier (b : HuangBump) (p : Polynomial ℝ)
    (hp : p.coeff 0 = 0) (z : ℂ) :
    huangSourceFourierComplex (huangPolynomialTest b p) z =
      p.eval₂ (algebraMap ℝ ℂ) (huangSourceFourierComplex (huangBumpConvolution b) z) := by
  classical
  let e (x : ℝ) := Complex.exp (-(z * (x : ℂ)) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hIntegrable (j : ℕ) (hj : j∈p.support) :
      Integrable (fun x => e x*((p.coeff j:ℂ)*(huangConvolutionTest b j x:ℂ))) := by
    have hj₀ : j≠0 := fun h => (Polynomial.mem_support_iff.mp hj) (h ▸ hp)
    simp only [huangConvolutionTest,ite_eq_right hj₀]
    obtain ⟨hC,hS⟩ := actual_convolution_power_properties b (j-1)
    have hC' := Complex.continuous_ofReal.comp hC
    have hS' : HasCompactSupport (fun x =>
        (huangPositiveConvolutionPower (huangBumpConvolution b) (j-1) x : ℂ)) :=
      hS.mono (by intro x hx; contrapose! hx; simpa using hx)
    exact (he.mul (continuous_const.mul hC')).integrable_of_hasCompactSupport
      hS'.mul_left.mul_left
  rw [huangSourceFourierComplex,eval₂_eq_sum,Polynomial.sum_def]
  have hsum (x : ℝ) : (huangPolynomialTest b p x:ℂ) =
      ∑ j∈p.support,(p.coeff j:ℂ)*(huangConvolutionTest b j x:ℂ) := by
    unfold huangPolynomialTest
    push_cast
    rfl
  simp_rw [hsum,Finset.mul_sum]
  rw [integral_finsetSum _ hIntegrable]
  apply Finset.sum_congr rfl
  intro j hj
  have hj₀ : j≠0 := fun h => (Polynomial.mem_support_iff.mp hj) (h ▸ hp)
  have hFourier : huangSourceFourierComplex (huangConvolutionTest b j) z =
      (huangSourceFourierComplex (huangBumpConvolution b) z)^j := by
    rw [huangConvolutionTest, ite_eq_right hj₀, actual_convolution_power_fourier,
      Nat.sub_add_cancel (by omega)]
  change (∫ x, e x*((p.coeff j:ℂ)*(huangConvolutionTest b j x:ℂ))) =
    (p.coeff j:ℂ)*(huangSourceFourierComplex (huangBumpConvolution b) z)^j
  simp_rw [mul_left_comm (e _)]
  rw [integral_const_mul,←huangSourceFourierComplex,hFourier]

end WP.V5.Spectral.CriticalCountProof
