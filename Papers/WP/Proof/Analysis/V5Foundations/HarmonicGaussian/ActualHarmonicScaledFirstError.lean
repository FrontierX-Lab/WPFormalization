import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicRealEnvelope
/-! Bounded displacement is absorbed by the actual phase-difference estimate,
with the improved real Fourier integral at zero phase. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set Filter MeasureTheory

lemma harmonic_scaled_bounded_first_error (B:ℝ) (hB:0≤B) :
    ∃E:ℝ,0<E ∧ ∀h:ℕ,4≤h → ∀Y∈Icc (0:ℝ) y₀,∀m:ℕ,
      |(m:ℝ)-3*(h:ℝ)/2|≤B →
      |Real.sqrt (h:ℝ)*harmonicSumMass Y h m-
        Real.exp (-(((m:ℝ)-3*(h:ℝ)/2)/Real.sqrt (h:ℝ))^2/(2*harmonicVariance Y))/
          Real.sqrt (2*Real.pi*harmonicVariance Y)|≤E/(h:ℝ) := by
  obtain ⟨D0,hD0,hzero⟩ := harmonic_real_fourier_l1_first_rate
  obtain ⟨D1,hD1,hphase⟩ := harmonicFourier_phase_difference_error
  let E := (D0+D1*B)/(2*Real.pi)+1
  refine ⟨E,by dsimp [E];positivity,?_⟩
  intro h hh Y hY m hm
  let r := Real.sqrt (h:ℝ)
  let q := ((m:ℝ)-3*(h:ℝ)/2)/r
  let F : ℝ→ℂ := fun t => scaledHarmonicFourier Y h t-harmonicGaussianKernel Y t
  have hr : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<h by omega))
  have hrs : r^2=(h:ℝ) := Real.sq_sqrt (by positivity)
  have hhR : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hF : Integrable F volume :=
    (scaledHarmonicFourier_integrable Y hY h).sub (harmonicGaussianKernel_integrable Y hY)
  have hIq := real_fourier_phase_mul_integrable q F hF
  have hI0 : |(∫t:ℝ,F t).re|≤D0/(h:ℝ) := by
    have hre := integral_re hF
    simp only [RCLike.re_eq_complex_re] at hre
    rw [← hre]
    have hi := norm_integral_le_integral_norm (μ:=volume) (fun t => (F t).re)
    simp only [Real.norm_eq_abs] at hi
    exact hi.trans (by simpa only [F,Complex.sub_re] using (hzero Y hY h hh).2)
  have hIdiff : (∫t:ℝ,(Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)-1)*F t)=
      (∫t:ℝ,Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)*F t)-(∫t:ℝ,F t) := by
    rw [← integral_sub hIq hF]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by ring)
  have hPh := hphase Y hY h (by omega) q 0
  simp only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,sub_zero] at hPh
  change ‖∫t:ℝ,(Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)-1)*F t‖≤D1*|q|/r at hPh
  have hq : D1*|q|/r≤D1*B/(h:ℝ) := by
    calc
      _=D1*|(m:ℝ)-3*(h:ℝ)/2|/r^2 := by dsimp [q];rw [abs_div,abs_of_pos hr];ring
      _=D1*|(m:ℝ)-3*(h:ℝ)/2|/(h:ℝ) := by rw [hrs]
      _≤D1*B/(h:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hD1.le) hhR.le
  have hI : |(∫t:ℝ,Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)*F t).re|≤
      (D0+D1*B)/(h:ℝ) := by
    have he : (∫t:ℝ,Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)*F t).re=
        (∫t:ℝ,(Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)-1)*F t).re+(∫t:ℝ,F t).re := by
      rw [hIdiff,Complex.sub_re]
      ring
    rw [he]
    have ht := abs_add_le (∫t:ℝ,(Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)-1)*F t).re (∫t:ℝ,F t).re
    have hb := ((Complex.abs_re_le_norm _).trans hPh).trans hq
    exact ht.trans ((add_le_add hb hI0).trans_eq (by ring))
  have hM := harmonicSumMass_scaled_error_integral Y hY h m (by omega)
  change (r:ℂ)*(harmonicSumMass Y h m:ℂ)-
      ((Real.exp (-q^2/(2*harmonicVariance Y))/Real.sqrt (2*Real.pi*harmonicVariance Y):ℝ):ℂ)=
        ((2*Real.pi:ℝ):ℂ)⁻¹*(∫t:ℝ,Complex.exp (-(q:ℂ)*(t:ℂ)*Complex.I)*F t) at hM
  have hRe := congrArg Complex.re hM
  rw [← Complex.ofReal_inv] at hRe
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hRe
  change |r*harmonicSumMass Y h m-Real.exp (-q^2/(2*harmonicVariance Y))/Real.sqrt (2*Real.pi*harmonicVariance Y)|≤_
  rw [hRe,abs_mul,abs_of_nonneg (by positivity : 0≤(2*Real.pi)⁻¹)]
  calc
    _≤(2*Real.pi)⁻¹*((D0+D1*B)/(h:ℝ)) := mul_le_mul_of_nonneg_left hI (by positivity)
    _=((D0+D1*B)/(2*Real.pi))/(h:ℝ) := by ring
    _≤E/(h:ℝ) := div_le_div_of_nonneg_right (by dsimp [E];linarith) hhR.le

end WP.V5.FoundationsHarmonicGaussianProof
