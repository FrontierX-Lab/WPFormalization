import Papers.WP.Proof.HigherOrder.V5GaussianActualPhysicalGerms

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_positive_density_parameter (ν : ℝ) (hν : 0 < ν) : 0 < densityY ν := by
  have hs := densityY_spec ν hν.le
  by_contra hn
  have hz : densityY ν=0 := le_antisymm (le_of_not_gt hn) hs.1.1
  rw [hz,density_zero_value] at hs
  linarith only [hs.2,hν]

/-- Identification with the original CG3 numerator is made through the
actual fixed-order stationary integral and the SAME actual Morse inverse. -/
lemma gaussian_actual_numerator_physical (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (Y : ℝ) (hY : Y ∈ Ico (densityY ν) y₀) (n : ℕ) :
    gaussianNumeratorCoefficient L D n Y=
      ((PowerSeries.coeff (2*n) (extractionNumerator P p (XR Y)):ℝ):ℂ) := by
  have hY0 : 0 < Y := (gaussian_positive_density_parameter ν hν).trans_le hY.1
  have hx : XR Y ∈ Ioo (0:ℝ) xCritical := by
    refine ⟨?_,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hY0
  obtain ⟨B,β,Γ,hS,hB,hSr,hBr,hvar,hβ,hβ0,hfac,hΓ,hUi,hWa,hU0,hconj,hclose,hpost⟩ :=
    gaussian_actual_physical_germs P p Ω U L S Bc Yc Cfe Bfe ν hfamily hsource D hgeo Y hY hY0
  have he := raw_numerator_morse_coefficients_of_physical_germs P p hp (XR Y) hx S B β Γ
    (fun u => D.morseInverse (Y,u)) (fun u => gaussianNormalizingW D.phase (Y,u))
    hS hB hSr hBr hvar hβ hβ0 hfac hΓ hUi hWa hU0 hconj D.radius (2/D.radius)
    D.radius_pos (div_pos (by norm_num) D.radius_pos) hclose n n le_rfl
  calc _ = gaussianModelCoefficient (fun s w => gaussianTransformedAmplitude L D s (Y,w)) n :=
             gaussian_numerator_eq_model_coefficient p Ω U S Bc Yc ν D L n Y
       _ = gaussianModelCoefficient (extractionMorseGermAmplitude B Γ (XR Y) (fun u => D.morseInverse (Y,u))) n :=
             gaussian_model_coefficient_congr_germs _ _ n (fun s _hs => hpost s)
       _ = _ := he.symm

lemma gaussian_actual_extracted_physical (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (Y : ℝ) (hY : Y ∈ Ico (densityY ν) y₀) (n : ℕ) :
    gaussianExtractedCandidate L D n Y=(rawExtractedCoefficient P p n Y:ℂ) := by
  have hY0 : 0 < Y := (gaussian_positive_density_parameter ν hν).trans_le hY.1
  have hx : XR Y ∈ Ioo (0:ℝ) xCritical := by
    refine ⟨?_,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    simpa only [XR_zero] using XR_strictMonoOn y₀_pos.le hY.2.le hY0
  have hnum (i : ℕ) : ((PowerSeries.coeff (2*i) (extractionNumerator P p (XR Y)):ℝ):ℂ)=
      gaussianNumeratorCoefficient L D i Y :=
    (gaussian_actual_numerator_physical P p hp Ω U L S Bc Yc Cfe Bfe ν hfamily hsource hν D hgeo Y hY i).symm
  have he := rawExtractedCoefficient_complex_morse_convolution P p hp Y hx n
    (fun i => gaussianNumeratorCoefficient L D i Y) (fun i _hi => hnum i)
  rw [gaussian_extracted_candidate_eq_convolution]
  unfold scaledSeriesConvolution
  rw [he]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [(D.interior_trace Y hY).2.2.1]
  simp only [inv_pow,div_eq_mul_inv]

end WP.HigherOrder.V5
