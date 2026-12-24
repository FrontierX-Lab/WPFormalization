import Papers.WP.Proof.HigherOrder.V5GaussianNumeratorCoefficients
import Papers.WP.Proof.HigherOrder.V5ComplexFamilyBounds
import Papers.WP.Proof.Analysis.PoissonNormalizer

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.Analysis.V5 WP.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The complex parameter rescaling of the ACTUAL inverse Stirling series
is the inverse of the actual rescaled series, including zero rescaling. -/
lemma gaussian_complex_scaled_inverse (φ : PowerSeries ℝ) (hφ : PowerSeries.constantCoeff φ=1) (t : ℂ) :
    (PowerSeries.mk (fun n => ((PowerSeries.coeff n φ:ℝ):ℂ)*t^n))⁻¹=
      PowerSeries.mk (fun n => ((PowerSeries.coeff n φ⁻¹:ℝ):ℂ)*t^n) := by
  let H : PowerSeries ℝ →+* PowerSeries ℂ :=
    (PowerSeries.rescale t).comp (PowerSeries.map (algebraMap ℝ ℂ))
  have hH (ψ : PowerSeries ℝ) :
      PowerSeries.mk (fun n => ((PowerSeries.coeff n ψ:ℝ):ℂ)*t^n)=H ψ := by
    ext n
    simp only [H,RingHom.comp_apply,PowerSeries.coeff_mk,PowerSeries.coeff_rescale,PowerSeries.coeff_map]
    change ((PowerSeries.coeff n ψ:ℝ):ℂ)*t^n=t^n*((PowerSeries.coeff n ψ:ℝ):ℂ)
    ring
  have hc : PowerSeries.constantCoeff (H φ) ≠ 0 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [H,RingHom.comp_apply,PowerSeries.coeff_rescale,PowerSeries.coeff_map,pow_zero,one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff,hφ,map_one,ne_eq,one_ne_zero,not_false_eq_true]
  rw [hH φ,hH φ⁻¹]
  apply (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr
  rw [←map_mul,PowerSeries.inv_mul_cancel φ (by rw [hφ];norm_num),map_one]

lemma gaussian_extracted_candidate_eq_convolution (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ) (n : ℕ) (Y : ℂ) :
    gaussianExtractedCandidate L D n Y=
      scaledSeriesConvolution (gaussianNumeratorCoefficient L D)
        (fun j => PowerSeries.coeff j (poissonStirlingSeries⁻¹)) D.invDensity n Y := by
  unfold gaussianExtractedCandidate
  rw [gaussian_complex_scaled_inverse poissonStirlingSeries poissonStirlingSeries_constant (D.invDensity Y)]
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [PowerSeries.coeff_mk]
  ring

lemma gaussian_extracted_candidate_analytic (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius))) (n : ℕ) :
    AnalyticOnNhd ℂ (gaussianExtractedCandidate L D n) D.domain := by
  have he : gaussianExtractedCandidate L D n=
      scaledSeriesConvolution (gaussianNumeratorCoefficient L D)
        (fun j => PowerSeries.coeff j (poissonStirlingSeries⁻¹)) D.invDensity n :=
    funext (gaussian_extracted_candidate_eq_convolution p Ω U S Bc Yc ν D L n)
  rw [he]
  exact scaledSeriesConvolution_analyticOnNhd _ _ _ D.domain
    (gaussian_numerator_coefficient_analytic p Ω U S Bc Yc ν D L hT) D.density_analytic n

lemma gaussian_extracted_candidate_gevrey_one (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (Cg Bg Cp Bp M : ℝ) (hCg : 0 ≤ Cg) (hBg : 0 ≤ Bg) (hCp : 0 ≤ Cp) (hBp : 0 ≤ Bp) (hM : 0 ≤ M)
    (hnum : ∀ n Y, Y ∈ D.domain → ‖gaussianNumeratorCoefficient L D n Y‖ ≤ Cg*Bg^n*(n.factorial:ℝ))
    (hc : ∀ n, |PowerSeries.coeff n (poissonStirlingSeries⁻¹)| ≤ Cp*Bp^n*(n.factorial:ℝ))
    (hDensity : ∀ Y ∈ D.domain, ‖D.invDensity Y‖ ≤ M)
    (n : ℕ) (Y : ℂ) (hY : Y ∈ D.domain) :
    ‖gaussianExtractedCandidate L D n Y‖ ≤ Cg*Cp*(2*max Bg (Bp*M))^n*(n.factorial:ℝ) := by
  rw [gaussian_extracted_candidate_eq_convolution p Ω U S Bc Yc ν D L n Y]
  exact scaledSeriesConvolution_gevrey_one_bound _ _ _ Cg Bg Cp Bp M hCg hBg hCp hBp hM Y
    (fun i => hnum i Y hY) hc (hDensity Y hY) n

end WP.HigherOrder.V5
