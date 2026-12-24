import Papers.WP.Proof.Coefficients.UniformSaddleFourier
import Papers.WP.Proof.Coefficients.UniformSaddleMatching
import Papers.WP.Proof.Analysis.WeightMomentComplexification
import Mathlib.Data.Nat.Factorial.Cast

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.KernelMoments
open Set Filter WP.Coefficients
open scoped Topology

lemma actual_pgf_hasDerivAt (z : ℝ) (w : ℂ) (hn : H 0 ((z:ℂ)*w)≠0) :
    HasDerivAt (tiltedKernelPGF z)
      ((z:ℂ)*kernelLogSlope ((z:ℂ)*w)*tiltedKernelPGF z w) w := by
  have hh := (hasDerivAt_const w (H 0 (z:ℂ))).div
    ((H_differentiable 0 _).hasDerivAt.comp w ((hasDerivAt_id w).const_mul (z:ℂ))) hn
  convert hh using 1
  · rfl
  · unfold tiltedKernelPGF kernelLogSlope
    simp only [Function.comp_def,id_eq,mul_one,zero_mul,zero_sub]
    field_simp

lemma actual_pgf_one (z : ℝ) (hz : z∈Icc (0:ℝ) (r 0)) : tiltedKernelPGF z 1=1 := by
  have hn : H 0 (z:ℂ)≠0 := by intro he;have hh := H_zero_re_pos z hz;rw [he] at hh;norm_num at hh
  simp only [tiltedKernelPGF,mul_one,div_self hn]

lemma actual_pgf_deriv_one (z : ℝ) (hz : z∈Icc (0:ℝ) (r 0)) :
    deriv (tiltedKernelPGF z) 1=(unscaledMean z:ℂ) := by
  have hn : H 0 ((z:ℂ)*1)≠0 := by
    simp only [mul_one]
    intro he
    have hh := H_zero_re_pos z hz
    rw [he] at hh
    norm_num at hh
  rw [(actual_pgf_hasDerivAt z 1 hn).deriv,actual_pgf_one z hz,mul_one,mul_one]
  exact kernelComplexMean_real z

lemma actual_pgf_second_derivative (z : ℝ) (hz : z∈Icc (0:ℝ) (r 0)) :
    iteratedDeriv 2 (tiltedKernelPGF z) 1=
      (z:ℂ)^2*deriv kernelLogSlope (z:ℂ)+(unscaledMean z:ℂ)^2 := by
  obtain ⟨R,hR,hzero⟩ := unscaled_kernel_zero_free_radius
  have hzn : ‖(z:ℂ)‖<R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];exact hz.2.trans_lt hR
  have hA := kernelLogSlope_analyticAt R (fun w hw => hzero w hw.le) (z:ℂ) hzn
  have hn : H 0 (z:ℂ)≠0 := hzero _ hzn.le
  have hn1 : H 0 ((z:ℂ)*1)≠0 := by simpa only [mul_one] using hn
  have hnear : ∀ᶠ w : ℂ in 𝓝 1,H 0 ((z:ℂ)*w)≠0 :=
    ((H_differentiable 0 _).continuousAt.comp (by fun_prop)).eventually_ne hn1
  have he : deriv (tiltedKernelPGF z)=ᶠ[𝓝 (1:ℂ)]
      (fun w => (z:ℂ)*kernelLogSlope ((z:ℂ)*w)*tiltedKernelPGF z w) := by
    filter_upwards [hnear] with w hw
    exact (actual_pgf_hasDerivAt z w hw).deriv
  have hdA : HasDerivAt kernelLogSlope (deriv kernelLogSlope (z:ℂ)) ((z:ℂ)*1) := by
    simpa only [mul_one] using hA.differentiableAt.hasDerivAt
  have hd := ((hdA.comp 1 ((hasDerivAt_id (1:ℂ)).const_mul (z:ℂ))).const_mul (z:ℂ)).mul
    (actual_pgf_hasDerivAt z 1 hn1)
  have hd' : HasDerivAt (fun w => (z:ℂ)*kernelLogSlope ((z:ℂ)*w)*tiltedKernelPGF z w)
      ((z:ℂ)^2*deriv kernelLogSlope (z:ℂ)+(unscaledMean z:ℂ)^2) 1 := by
    convert hd using 1
    · rfl
    · simp only [Function.comp_def,mul_one,actual_pgf_one z hz]
      rw [←kernelComplexMean_real z]
      unfold kernelComplexMean
      ring
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact hd'.deriv

lemma actual_pgf_variance_identity (z : ℝ) (hz : z∈Icc (0:ℝ) (r 0)) :
    (iteratedDeriv 2 (tiltedKernelPGF z) 1).re+unscaledMean z-(unscaledMean z)^2=
      z*deriv unscaledMean z := by
  obtain ⟨R,hR,hzero⟩ := unscaled_kernel_zero_free_radius
  have hzn : ‖(z:ℂ)‖<R := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1];exact hz.2.trans_lt hR
  have hA := kernelLogSlope_analyticAt R (fun w hw => hzero w hw.le) (z:ℂ) hzn
  have hd := (hasDerivAt_id (z:ℂ)).mul hA.differentiableAt.hasDerivAt
  have he : deriv kernelComplexMean (z:ℂ)=kernelLogSlope (z:ℂ)+(z:ℂ)*deriv kernelLogSlope (z:ℂ) := by
    change deriv (fun w:ℂ => w*kernelLogSlope w) (z:ℂ)=_
    simpa only [Pi.mul_def,id_eq,one_mul] using hd.deriv
  rw [(unscaledMean_hasDerivAt z hz).deriv,he,actual_pgf_second_derivative z hz,unscaledMean_eq_logSlope]
  simp only [←Complex.ofReal_pow,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

lemma actual_factorial_moment_hasSum (z : ℝ) (hz : 0<z) (hzr : z≤r 0) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k:ℝ)*tiltedKernelMass z 1 n)
      (iteratedDeriv k (tiltedKernelPGF z) 1).re := by
  obtain ⟨R,hR,hA⟩ := tiltedKernelPower_analytic_radius z hz hzr 1
  have hdiff : DifferentiableOn ℂ (tiltedKernelPGF z) (Metric.ball 0 R) := by
    simpa only [pow_one] using hA.differentiableOn
  have hs := (Analysis.monomial_iteratedDeriv_coeff_hasSum_on_ball (tiltedKernelPGF z) R hR hdiff k).mapL Complex.reCLM
  convert hs using 1
  · funext n
    have hc : WP.coeff (tiltedKernelPGF z) n=(tiltedKernelMass z 1 n:ℂ) := by
      simpa only [pow_one] using tiltedKernelPower_coeff_complex z 1 n
    rw [hc]
    simp only [Complex.reCLM_apply,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re]
  · rfl

end WP.V5.CoefficientsVolume.KernelMoments
