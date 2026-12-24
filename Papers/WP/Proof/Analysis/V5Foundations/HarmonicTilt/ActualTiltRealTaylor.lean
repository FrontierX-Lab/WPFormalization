import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltCharacteristic
/-! Cubic complex and fourth-order real errors come directly from the
proved actual centered moments. No analytic error is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma actual_centered_tilt_cosine_hasSum {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η) (t:ℝ) :
    HasSum (fun n:ℕ => tiltedMass Y ρ n*Real.cos (((n:ℝ)-harmonicTiltMean Y ρ)*t))
      (centeredTilt Y ρ t).re := by
  convert Complex.hasSum_re (actual_centered_tilt_hasSum hη hzero Y hY ρ hρ hρR t) using 1
  ext n
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_re]

lemma actual_centered_tilt_cubic {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (D:ℝ) (h3:Summable (fun n:ℕ => |(n:ℝ)-harmonicTiltMean Y ρ|^3*tiltedMass Y ρ n))
    (hD:(∑'n:ℕ,|(n:ℝ)-harmonicTiltMean Y ρ|^3*tiltedMass Y ρ n) ≤ D) (t:ℝ) :
    ‖centeredTilt Y ρ t-(1-(tiltedVariance Y ρ:ℂ)/2*(t:ℂ)^2)‖ ≤ D*|t|^3 := by
  let μ := harmonicTiltMean Y ρ
  let v := tiltedVariance Y ρ
  have hQ := actual_tilt_law hη hzero Y hY ρ hρ hρR
  have h0 := Complex.hasSum_ofReal.mpr hQ.2
  have h1 := Complex.hasSum_ofReal.mpr (actual_centered_tilt_mean_zero hη hzero Y hY ρ hρ hρR)
  have h2 := Complex.hasSum_ofReal.mpr (actual_tilt_variance_summable hη hzero Y hY ρ hρ hρR).hasSum
  have hs := (((actual_centered_tilt_hasSum hη hzero Y hY ρ hρ hρR t).sub h0).sub
    (h1.mul_left ((t:ℂ)*Complex.I))).add (h2.mul_left ((t:ℂ)^2/2))
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_zero,sub_zero] at hs
  have he := hs.norm_le_of_bounded (h3.hasSum.mul_right (|t|^3)) (fun n => by
    have hq : 0 ≤ tiltedMass Y ρ n := (hQ.1 n).le
    change ‖(tiltedMass Y ρ n:ℂ)*Complex.exp ((((n:ℝ)-μ)*t:ℝ)*Complex.I)-
      (tiltedMass Y ρ n:ℂ)-((t:ℂ)*Complex.I)*(((n:ℝ)-μ)*tiltedMass Y ρ n:ℝ)+
        ((t:ℂ)^2/2)*(((n:ℝ)-μ)^2*tiltedMass Y ρ n:ℝ)‖ ≤ _
    have hid : (tiltedMass Y ρ n:ℂ)*Complex.exp ((((n:ℝ)-μ)*t:ℝ)*Complex.I)-
        (tiltedMass Y ρ n:ℂ)-((t:ℂ)*Complex.I)*(((n:ℝ)-μ)*tiltedMass Y ρ n:ℝ)+
          ((t:ℂ)^2/2)*(((n:ℝ)-μ)^2*tiltedMass Y ρ n:ℝ) =
      (tiltedMass Y ρ n:ℂ)*(Complex.exp ((((n:ℝ)-μ)*t:ℝ)*Complex.I)-
        (1+(((n:ℝ)-μ)*t:ℝ)*Complex.I-((((n:ℝ)-μ)*t:ℝ):ℂ)^2/2)) := by
      push_cast
      ring
    rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    have hb := mul_le_mul_of_nonneg_left (complex_unit_exponential_cubic (((n:ℝ)-μ)*t)) hq
    convert hb using 1
    rw [abs_mul,mul_pow]
    ring)
  change ‖centeredTilt Y ρ t-1+((t:ℂ)^2/2)*(v:ℂ)‖ ≤ _ at he
  have hid : centeredTilt Y ρ t-1+((t:ℂ)^2/2)*(v:ℂ)=
      centeredTilt Y ρ t-(1-(v:ℂ)/2*(t:ℂ)^2) := by ring
  rw [hid] at he
  exact he.trans (mul_le_mul_of_nonneg_right hD (by positivity))

lemma actual_centered_tilt_real_fourth {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (Y:ℝ) (hY:Y∈Icc (0:ℝ) y₀) (ρ:ℝ) (hρ:0 < ρ) (hρR:ρ < 1+η)
    (D:ℝ) (h4:Summable (fun n:ℕ => |(n:ℝ)-harmonicTiltMean Y ρ|^4*tiltedMass Y ρ n))
    (hD:(∑'n:ℕ,|(n:ℝ)-harmonicTiltMean Y ρ|^4*tiltedMass Y ρ n) ≤ D) (t:ℝ) :
    |(centeredTilt Y ρ t).re-(1-tiltedVariance Y ρ/2*t^2)| ≤ D*|t|^4 := by
  let μ := harmonicTiltMean Y ρ
  let v := tiltedVariance Y ρ
  have hQ := actual_tilt_law hη hzero Y hY ρ hρ hρR
  have hs := ((actual_centered_tilt_cosine_hasSum hη hzero Y hY ρ hρ hρR t).sub hQ.2).add
    ((actual_tilt_variance_summable hη hzero Y hY ρ hρ hρR).hasSum.mul_right (t^2/2))
  have he := hs.norm_le_of_bounded (h4.hasSum.mul_right (|t|^4)) (fun n => by
    have hq : 0 ≤ tiltedMass Y ρ n := (hQ.1 n).le
    have hid : tiltedMass Y ρ n*Real.cos (((n:ℝ)-μ)*t)-tiltedMass Y ρ n+
        (((n:ℝ)-μ)^2*tiltedMass Y ρ n)*(t^2/2)=
      tiltedMass Y ρ n*(Real.cos (((n:ℝ)-μ)*t)-(1-(((n:ℝ)-μ)*t)^2/2)) := by ring
    change ‖tiltedMass Y ρ n*Real.cos (((n:ℝ)-μ)*t)-tiltedMass Y ρ n+
        (((n:ℝ)-μ)^2*tiltedMass Y ρ n)*(t^2/2)‖ ≤ _
    rw [hid,Real.norm_eq_abs,abs_mul,abs_of_nonneg hq]
    have hb := WP.V5.FoundationsHarmonicGaussianProof.real_cosine_fourth_bound (((n:ℝ)-μ)*t)
    have hb' : |Real.cos (((n:ℝ)-μ)*t)-(1-(((n:ℝ)-μ)*t)^2/2)| ≤ |((n:ℝ)-μ)*t|^4 := by
      nlinarith [pow_nonneg (abs_nonneg (((n:ℝ)-μ)*t)) 4]
    have hh := mul_le_mul_of_nonneg_left hb' hq
    convert hh using 1
    rw [abs_mul,mul_pow]
    ring)
  rw [Real.norm_eq_abs] at he
  change |(centeredTilt Y ρ t).re-1+v*(t^2/2)| ≤ _ at he
  have hid : (centeredTilt Y ρ t).re-1+v*(t^2/2)=(centeredTilt Y ρ t).re-(1-v/2*t^2) := by ring
  rw [hid] at he
  exact he.trans (mul_le_mul_of_nonneg_right hD (by positivity))

end WP.V5.FoundationsTiltedSaddleProof
