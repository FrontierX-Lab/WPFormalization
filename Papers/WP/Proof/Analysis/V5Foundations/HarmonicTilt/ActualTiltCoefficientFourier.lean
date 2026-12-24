import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltCoefficientNormalization
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.UniformRealFourierDefinitions
import Papers.WP.Proof.Analysis.HarmonicFourierScaling
/-! Exact Cauchy/Fourier and real scaling identities for the same actual
coefficient. The original saddle relation is the sole centering condition. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter MeasureTheory
open scoped Topology

lemma actual_tilt_saddle_fourier {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (h m:ℕ) (hh:0 < h) (hS:harmonicTiltMean Y ρ=(m:ℝ)/(h:ℝ)) :
    tiltedSumMass Y ρ h m=(2*Real.pi)⁻¹*
      ∫t:ℝ in (-Real.pi)..Real.pi,(centeredTilt Y ρ t^h).re := by
  have hhR : (h:ℝ)≠0 := by exact_mod_cast hh.ne'
  have hmR : (h:ℝ)*harmonicTiltMean Y ρ=(m:ℝ) := by rw [hS];field_simp
  have hmC : (h:ℂ)*(harmonicTiltMean Y ρ:ℂ)=(m:ℂ) := by exact_mod_cast hmR
  have he : (fun t:ℝ => Complex.exp (-(m:ℂ)*(t:ℂ)*Complex.I)*
      tiltedPGF Y ρ (Complex.exp ((t:ℂ)*Complex.I))^h)=
      (fun t:ℝ => centeredTilt Y ρ t^h) := by
    ext t
    unfold centeredTilt
    rw [mul_pow,←Complex.exp_nat_mul]
    congr 1
    congr 1
    rw [←hmC]
    ring
  have hcoef := coeff_eq_symmetric_fourier_integral (fun w:ℂ => tiltedPGF Y ρ w^h)
    ((actual_tiltPGF_diffOn hη hzero Y hY ρ hρ hρR).pow h) m
  rw [he] at hcoef
  have hre := congrArg Complex.re hcoef
  simp only [←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hre
  have hcont := (actual_centered_tilt_continuous_real hη hzero Y hY ρ hρ hρR).pow h
  have hReal : (∫t:ℝ in (-Real.pi)..Real.pi,centeredTilt Y ρ t^h).re=
      ∫t:ℝ in (-Real.pi)..Real.pi,(centeredTilt Y ρ t^h).re := by
    simpa only [RCLike.re_eq_complex_re,Pi.pow_apply] using
      (intervalIntegral.intervalIntegral_re (hcont.intervalIntegrable (μ:=volume) (-Real.pi) Real.pi)).symm
  rw [hReal] at hre
  exact hre

lemma scaledRealFourier_integral (f:ℝ→ℂ) (h:ℕ) (hh:0 < h) :
    (∫t:ℝ,scaledRealFourier f h t)=Real.sqrt (h:ℝ)*
      ∫t:ℝ in (-Real.pi)..Real.pi,(f t^h).re := by
  let r := Real.sqrt (h:ℝ)
  let G : ℝ→ℝ := fun t => (f (t/r)^h).re
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hh)
  have hInt := intervalIntegral.integral_comp_mul_left G hr.ne' (a:= -Real.pi) (b:=Real.pi)
  rw [show r*(-Real.pi)=-(Real.pi*r) by ring,show r*Real.pi=Real.pi*r by ring] at hInt
  have he : (fun t:ℝ => (f t^h).re)=(fun t:ℝ => G (r*t)) := by
    ext t
    dsimp [G]
    rw [show r*t/r=t by field_simp]
  have hfull : (∫t:ℝ,scaledRealFourier f h t)=∫t:ℝ in (-(Real.pi*r))..(Real.pi*r),G t := by
    rw [scaledRealFourier_indicator,integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by nlinarith [mul_pos Real.pi_pos hr] : -(Real.pi*r) ≤ Real.pi*r)]
  rw [he,hInt,hfull]
  simp only [smul_eq_mul]
  dsimp [r]
  field_simp [show Real.sqrt (h:ℝ)≠0 from hr.ne']

lemma actual_tilt_saddle_scaled_fourier {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (h m:ℕ) (hh:0 < h) (hS:harmonicTiltMean Y ρ=(m:ℝ)/(h:ℝ)) :
    Real.sqrt (h:ℝ)*tiltedSumMass Y ρ h m=(2*Real.pi)⁻¹*
      ∫t:ℝ,scaledRealFourier (fun u:ℝ => centeredTilt Y ρ u) h t := by
  rw [actual_tilt_saddle_fourier hη hzero Y hY ρ hρ hρR h m hh hS,
    scaledRealFourier_integral _ h hh]
  ring

end WP.V5.FoundationsTiltedSaddleProof
