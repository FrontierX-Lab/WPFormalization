import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicRealDamping
import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.HarmonicOuterFirstRate
/-! The actual Fourier cutoff has a globally integrable real-error envelope
of order h^-1, including both tails. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis MeasureTheory Filter Set

lemma harmonic_real_fourier_envelope : ∃δ C β γ ρ:ℝ,
    0<δ ∧ 0<C ∧ 0<β ∧ 0<γ ∧ 0≤ρ ∧ ρ<1 ∧
      ∀Y∈Icc (0:ℝ) y₀,∀h:ℕ,4≤h → ∀t:ℝ,
        |(scaledHarmonicFourier Y h t).re-(harmonicGaussianKernel Y t).re|≤
          (C/(h:ℝ))*(|t|^4+|t|^6)*Real.exp (-β*t^2)+
            geometricOuterEnvelope ρ h t+gaussianOuterTail δ γ h t := by
  obtain ⟨δE,C,β,hδE,hC,hβ,herror⟩ := harmonic_real_central_damped_error
  obtain ⟨c,B,s,hc,hB,hs,hvar⟩ := harmonic_uniform_bounds
  let δ := min δE Real.pi
  have hδ : 0<δ := lt_min hδE Real.pi_pos
  have hδπ : δ≤Real.pi := min_le_right _ _
  obtain ⟨ρ,hρ,hρ1,hgap⟩ := harmonicCharacteristic_uniform_gap δ hδ hδπ
  refine ⟨δ,C,β,c/2,ρ,hδ,hC,hβ,by positivity,hρ,hρ1,?_⟩
  intro Y hY h hh t
  let r := Real.sqrt (h:ℝ)
  let u := t/r
  have hr : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<h by omega))
  have huAbs : |u|=|t|/r := by dsimp [u];rw [abs_div,abs_of_pos hr]
  have hG : ‖harmonicGaussianKernel Y t‖≤Real.exp (-(c/2)*t^2) := by
    rw [harmonicGaussianKernel_norm]
    apply Real.exp_le_exp.mpr
    have hv := (hvar Y hY).2.2.1
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg t)]
  have hEnv : 0≤(C/(h:ℝ))*(|t|^4+|t|^6)*Real.exp (-β*t^2) := by positivity
  have hGeo : 0≤geometricOuterEnvelope ρ h t := by unfold geometricOuterEnvelope;split_ifs <;> positivity
  have hTail : 0≤gaussianOuterTail δ (c/2) h t := by unfold gaussianOuterTail;split_ifs <;> positivity
  by_cases hInner : |t|≤δ*r
  · have huδ : |u|≤δ := by rw [huAbs];exact (div_le_iff₀ hr).mpr hInner
    have hCut : |t|≤Real.pi*r := hInner.trans (mul_le_mul_of_nonneg_right hδπ hr.le)
    have he := herror Y hY h hh t (huδ.trans (min_le_left _ _))
    rw [scaledHarmonicFourier,ite_eq_left hCut]
    nlinarith
  · have hOut : δ*r < |t| := lt_of_not_ge hInner
    have hTailEq : gaussianOuterTail δ (c/2) h t=Real.exp (-(c/2)*t^2) := by
      unfold gaussianOuterTail
      rw [ite_eq_left hOut]
    by_cases hCut : |t|≤Real.pi*r
    · have huPi : u∈Icc (-Real.pi) Real.pi := by
        apply abs_le.mp
        rw [huAbs]
        exact (div_le_iff₀ hr).mpr hCut
      have huδ : δ≤|u| := by rw [huAbs];exact (le_div_iff₀ hr).mpr hOut.le
      have hChar := hgap Y hY u huPi huδ
      have hPower : ‖centeredHarmonic Y (u:ℂ)^h‖≤ρ^h := by
        rw [norm_pow,centeredHarmonic_norm_real]
        exact pow_le_pow_left₀ (norm_nonneg _) hChar h
      have habs : |(centeredHarmonic Y (u:ℂ)^h).re-(harmonicGaussianKernel Y t).re|≤
          ‖centeredHarmonic Y (u:ℂ)^h‖+‖harmonicGaussianKernel Y t‖ := by
        exact (show _≤‖centeredHarmonic Y (u:ℂ)^h-harmonicGaussianKernel Y t‖ from
          by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (centeredHarmonic Y (u:ℂ)^h-harmonicGaussianKernel Y t)).trans (norm_sub_le _ _)
      rw [scaledHarmonicFourier,ite_eq_left hCut,geometricOuterEnvelope,ite_eq_left hCut,hTailEq]
      exact (habs.trans (add_le_add hPower hG)).trans (by linarith)
    · rw [scaledHarmonicFourier,ite_eq_right hCut,Complex.zero_re,zero_sub,abs_neg,hTailEq]
      exact ((Complex.abs_re_le_norm _).trans hG).trans (by linarith)

lemma harmonic_real_fourier_l1_first_rate :
    ∃D:ℝ,0<D ∧ ∀Y∈Icc (0:ℝ) y₀,∀h:ℕ,4≤h →
      Integrable (fun t:ℝ => |(scaledHarmonicFourier Y h t).re-(harmonicGaussianKernel Y t).re|) volume ∧
      (∫t:ℝ,|(scaledHarmonicFourier Y h t).re-(harmonicGaussianKernel Y t).re|)≤D/(h:ℝ) := by
  obtain ⟨δ,C,β,γ,ρ,hδ,hC,hβ,hγ,hρ,hρ1,hpoint⟩ := harmonic_real_fourier_envelope
  obtain ⟨G,hG,hGeo⟩ := geometric_outer_first_rate ρ hρ hρ1
  let I4 := ∫t:ℝ,|t|^4*Real.exp (-β*t^2)
  let I6 := ∫t:ℝ,|t|^6*Real.exp (-β*t^2)
  let I2 := ∫t:ℝ,|t|^2*Real.exp (-γ*t^2)
  have hI4 : 0≤I4 := integral_nonneg (fun t => by positivity)
  have hI6 : 0≤I6 := integral_nonneg (fun t => by positivity)
  have hI2 : 0≤I2 := integral_nonneg (fun t => by positivity)
  let D := C*(I4+I6)+G+I2/δ^2+1
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro Y hY h hh
  have hhp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hA4 := abs_pow_gaussian_integrable β hβ 4
  have hA6 := abs_pow_gaussian_integrable β hβ 6
  have hA : Integrable (fun t:ℝ => (C/(h:ℝ))*(|t|^4+|t|^6)*Real.exp (-β*t^2)) volume := by
    convert (hA4.add hA6).const_mul (C/(h:ℝ)) using 1
    ext t
    simp only [Pi.add_apply]
    ring
  have hO := geometricOuterEnvelope_integrable ρ h
  have hT := gaussianOuterTail_integrable δ γ hγ h
  have hSmall : Integrable (fun t:ℝ => |(scaledHarmonicFourier Y h t).re-(harmonicGaussianKernel Y t).re|) volume := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,RCLike.re_eq_complex_re] using
      ((scaledHarmonicFourier_integrable Y hY h).re.sub (harmonicGaussianKernel_integrable Y hY).re).norm
  refine ⟨hSmall,?_⟩
  have hIA : (∫t:ℝ,(C/(h:ℝ))*(|t|^4+|t|^6)*Real.exp (-β*t^2))=(C/(h:ℝ))*(I4+I6) := by
    calc
      _=(∫t:ℝ,(C/(h:ℝ))*(|t|^4*Real.exp (-β*t^2)+|t|^6*Real.exp (-β*t^2))) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun t => by ring)
      _=(C/(h:ℝ))*(∫t:ℝ,|t|^4*Real.exp (-β*t^2)+|t|^6*Real.exp (-β*t^2)) := integral_const_mul _ _
      _=_ := by
        congr 1
        exact integral_add hA4 hA6
  calc
    _≤∫t:ℝ,(C/(h:ℝ))*(|t|^4+|t|^6)*Real.exp (-β*t^2)+
        geometricOuterEnvelope ρ h t+gaussianOuterTail δ γ h t :=
      integral_mono hSmall ((hA.add hO).add hT) (hpoint Y hY h hh)
    _=(C/(h:ℝ))*(I4+I6)+(∫t:ℝ,geometricOuterEnvelope ρ h t)+(∫t:ℝ,gaussianOuterTail δ γ h t) := by
      have he1 := integral_add hA hO
      have he2 := integral_add (hA.add hO) hT
      simp only [Pi.add_apply] at he1 he2
      rw [he2,he1,hIA]
    _≤(C/(h:ℝ))*(I4+I6)+G/(h:ℝ)+I2/(δ^2*(h:ℝ)) :=
      add_le_add (add_le_add le_rfl (hGeo h (by omega))) (gaussian_outer_first_rate δ γ hδ hγ h (by omega))
    _=(C*(I4+I6)+G+I2/δ^2)/(h:ℝ) := by ring
    _≤D/(h:ℝ) := div_le_div_of_nonneg_right (by dsimp [D];linarith) hhp.le

end WP.V5.FoundationsHarmonicGaussianProof
