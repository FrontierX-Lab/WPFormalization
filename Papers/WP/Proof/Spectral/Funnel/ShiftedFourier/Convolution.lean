import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.Shift
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ShiftedFourier
open MeasureTheory Set Complex CriticalCountProof
open scoped Convolution FourierTransform

lemma twist_real_convolution (h g : ℝ → ℝ) (tau : ℝ) :
    exponentialTwist (fun x => (realConvolution h g x : ℂ)) tau =
      (exponentialTwist (fun x => (h x : ℂ)) tau) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
        (exponentialTwist (fun x => (g x : ℂ)) tau) := by
  funext x
  change (Complex.ofReal (∫ t, h t * g (x-t))) * Complex.exp ((tau : ℂ) * (x : ℂ)) = _
  rw [← integral_complex_ofReal, ← integral_mul_const, convolution_def]
  apply integral_congr_ae
  filter_upwards [] with t
  have he : Complex.exp ((tau : ℂ) * (x : ℂ)) =
      Complex.exp ((tau : ℂ) * (t : ℂ)) *
        Complex.exp ((tau : ℂ) * ((x-t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  dsimp [exponentialTwist]
  simp only [Complex.ofReal_mul]
  ring

lemma real_convolution_transform (h g : ℝ → ℝ)
    (hh : Continuous h) (hg : Continuous g) (hhc : HasCompactSupport h)
    (hgc : HasCompactSupport g) (z : ℂ) :
    unscaledTransform (fun x => (realConvolution h g x : ℂ)) z =
      unscaledTransform (fun x => (h x : ℂ)) z * unscaledTransform (fun x => (g x : ℂ)) z := by
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hhi : Integrable (exponentialTwist (fun x => (h x : ℂ)) z.im) :=
    ((Complex.continuous_ofReal.comp hh).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hhc.comp_left (by simp)).mul_right)
  have hgi : Integrable (exponentialTwist (fun x => (g x : ℂ)) z.im) :=
    ((Complex.continuous_ofReal.comp hg).mul (by fun_prop)).integrable_of_hasCompactSupport
      ((hgc.comp_left (by simp)).mul_right)
  rw [hz, ← transform_exponential_twist, twist_real_convolution, transform_real_frequency,
    Real.fourier_smul_convolution_eq hhi hgi, smul_eq_mul,
    ← transform_real_frequency, ← transform_real_frequency,
    transform_exponential_twist, transform_exponential_twist]

lemma positive_power_continuous_compact (h : ℝ → ℝ) (hh : Continuous h)
    (hc : HasCompactSupport h) (n : ℕ) :
    Continuous (huangPositiveConvolutionPower h n) ∧
      HasCompactSupport (huangPositiveConvolutionPower h n) := by
  induction n with
  | zero => exact ⟨hh, hc⟩
  | succ n ih =>
    exact ⟨realConvolution_continuous hh ih.1 ih.2, realConvolution_compact hc ih.2⟩

/-- The source's actual Fourier power dictionary at ALL complex frequencies. -/
theorem positive_power_transform (h : ℝ → ℝ) (hh : Continuous h)
    (hc : HasCompactSupport h) (n : ℕ) (z : ℂ) :
    unscaledTransform (fun x => (huangPositiveConvolutionPower h n x : ℂ)) z =
      unscaledTransform (fun x => (h x : ℂ)) z ^ (n+1) := by
  induction n with
  | zero => simp only [huangPositiveConvolutionPower_zero, zero_add, pow_one]
  | succ n ih =>
    have hp := positive_power_continuous_compact h hh hc n
    change unscaledTransform (fun x => (realConvolution h (huangPositiveConvolutionPower h n) x : ℂ)) z = _
    rw [real_convolution_transform h _ hh hp.1 hc hp.2, ih]
    simp only [pow_succ']

end WP.V5.Spectral.ShiftedFourier
