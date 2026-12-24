import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.UnscaledDerivative
import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.MultiplierAnalytic

/-! Explicit FIRST derivative of the original exponentially twisted compact
bump, and the actual unscaled Fourier derivative identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier
open scoped _root_.Topology FourierTransform

def twistedBump (b : HuangBump) (tau u : ℝ) : ℂ :=
  ((huangBumpConvolution b u*Real.exp (tau*u) : ℝ) : ℂ)

lemma twisted_bump_smooth_compact (b : HuangBump) (tau : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twistedBump b tau) ∧ HasCompactSupport (twistedBump b tau) := by
  have hh : ContDiff ℝ (⊤ : ℕ∞) (huangBumpConvolution b) :=
    real_convolution_smooth b.compact_support b.smooth b.smooth.continuous
  refine ⟨Complex.ofRealCLM.contDiff.comp (hh.mul (by fun_prop)), ?_⟩
  exact ((bump_convolution_compact b).mul_right).comp_left (by simp)

lemma twisted_bump_deriv (b : HuangBump) (tau u : ℝ) :
    deriv (twistedBump b tau) u =
      (((deriv (huangBumpConvolution b) u+tau*huangBumpConvolution b u)*Real.exp (tau*u) : ℝ) : ℂ) := by
  have hh : ContDiff ℝ (⊤ : ℕ∞) (huangBumpConvolution b) :=
    real_convolution_smooth b.compact_support b.smooth b.smooth.continuous
  have hd : HasDerivAt (huangBumpConvolution b) (deriv (huangBumpConvolution b) u) u :=
    ((hh.differentiable (by simp)).differentiableAt).hasDerivAt
  have he := (Real.hasDerivAt_exp (tau*u)).comp u ((hasDerivAt_id u).const_mul tau)
  have hm := (hd.mul he).ofReal_comp
  change HasDerivAt (twistedBump b tau)
    (((deriv (huangBumpConvolution b) u*Real.exp (tau*u) +
      huangBumpConvolution b u*(Real.exp (tau*u)*(tau*1)) : ℝ) : ℂ)) u at hm
  rw [hm.deriv]
  congr 1
  ring

lemma unscaled_real_transform_norm (g : ℝ → ℂ) (r : ℝ) :
    ‖unscaledTransform g (r : ℂ)‖ ≤ ∫ u : ℝ, ‖g u‖ := by
  unfold unscaledTransform
  calc
    _ ≤ ∫ u : ℝ, ‖g u*Complex.exp (-Complex.I*(r : ℂ)*(u : ℂ))‖ := norm_integral_le_integral_norm _
    _ = _ := by
      congr 1
      funext u
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_im,
        mul_zero, zero_mul, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
        sub_zero, Real.exp_zero, mul_one]

lemma twisted_bump_frequency_bound (b : HuangBump) (tau r : ℝ) :
    |r| *‖unscaledTransform (twistedBump b tau) (r : ℂ)‖ ≤
      ∫ u : ℝ, ‖deriv (twistedBump b tau) u‖ := by
  obtain ⟨hd,hc⟩ := twisted_bump_smooth_compact b tau
  have hi : Integrable (twistedBump b tau) := hd.continuous.integrable_of_hasCompactSupport hc
  have hdi : Integrable (deriv (twistedBump b tau)) :=
    (hd.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  have hh := unscaled_real_transform_norm (deriv (twistedBump b tau)) r
  rw [unscaled_fourier_deriv _ hi (hd.differentiable (by simp)) hdi r,
    norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

end WP.V5.Spectral.FiniteCauchy
