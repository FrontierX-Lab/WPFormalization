import Papers.WP.Proof.HigherOrder.V5PoissonQuotientConvolution
import Papers.WP.Proof.HigherOrder.V5ActualCanonicalG1
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder.Repr2 PowerSeries Set

def correctedEvenSeries (P:PsiTheory) (p:ℕ) (x:ℝ) : Series :=
  WP.Analysis.extractionEvenNumerator P p x*(poissonDensitySeries x)⁻¹

lemma poisson_density_unit (x:ℝ) : constantCoeff (poissonDensitySeries x)=1 := by
  change PowerSeries.coeff 0 poissonStirlingSeries/(Psi x)^0=1
  simp only [pow_zero,div_one,coeff_zero_eq_constantCoeff,poissonStirlingSeries_constant]

lemma corrected_even_constant (P:PsiTheory) (p:ℕ) (x:ℝ) :
    constantCoeff (correctedEvenSeries P p x)=1 := by
  have he : constantCoeff (WP.Analysis.extractionEvenNumerator P p x)=1 := by
    rw [←coeff_zero_eq_constantCoeff,WP.Analysis.extractionEvenNumerator,PowerSeries.coeff_mk,
      Nat.mul_zero,coeff_zero_eq_constantCoeff,extractionNumerator_constant]
  rw [correctedEvenSeries,map_mul,constantCoeff_inv,he,poisson_density_unit,inv_one,mul_one]

lemma corrected_even_actual_raw (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (x:ℝ)
    (hx:x∈Ioo (0:ℝ) xCritical) (j:ℕ) :
    PowerSeries.coeff j (correctedEvenSeries P p x)=rawExtractedCoefficient P p j (inverseY x) := by
  have hxy := (inverseY_branch x ⟨hx.1.le,hx.2⟩).2
  rw [rawExtractedCoefficient,hxy,
    WP.Analysis.raw_extraction_even_product_coefficient P p hp x hx j,
    correctedEvenSeries,poisson_density_series_rescale,
    ←WP.Analysis.powerSeries_rescale_inv_unit _ _ (by simp)]

lemma even_numerator_corrected_product (P:PsiTheory) (p:ℕ) (x:ℝ) :
    WP.Analysis.extractionEvenNumerator P p x=correctedEvenSeries P p x*poissonDensitySeries x := by
  have hd : constantCoeff (poissonDensitySeries x)≠0 := by rw [poisson_density_unit];norm_num
  rw [correctedEvenSeries,mul_assoc,PowerSeries.inv_mul_cancel _ hd,mul_one]

lemma even_numerator_corrected_convolution (P:PsiTheory) (p j:ℕ) (x:ℝ) :
    PowerSeries.coeff (2*j) (extractionNumerator P p x)=
      ∑ i∈Finset.range (j+1),PowerSeries.coeff i (correctedEvenSeries P p x)*
        PowerSeries.coeff (j-i) poissonStirlingSeries/(Psi x)^(j-i) := by
  have ht : PowerSeries.coeff j (WP.Analysis.extractionEvenNumerator P p x)=
      PowerSeries.coeff (2*j) (extractionNumerator P p x) := by
    rw [WP.Analysis.extractionEvenNumerator,PowerSeries.coeff_mk]
  rw [←ht]
  rw [even_numerator_corrected_product,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [poissonDensitySeries,PowerSeries.coeff_mk]
  ring

lemma actual_corrected_even_coefficient_bound (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (j:ℕ) :
    ∃ D:ℝ, 0 < D ∧ ∀ x∈Ioo (0:ℝ) xCritical,
      |PowerSeries.coeff j (correctedEvenSeries P p x)|  ≤  D := by
  obtain ⟨C,B,-,-,hC,hB,-,-,hExt,-,-,-⟩ := actual_canonical_expansion P p hp
  obtain ⟨Ω,F,-,hcover,-,htrace,hbound⟩ := hExt
  refine ⟨C*B^j*(j.factorial:ℝ),by positivity,?_⟩
  intro x hx
  obtain ⟨hY,hxy⟩ := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hYpos:0 < inverseY x := by
    by_contra hh
    have he:inverseY x=0 := by linarith [hY.1]
    rw [he,XR_zero] at hxy
    linarith [hx.1]
  have he:extractedCoefficient P p j (inverseY x)=rawExtractedCoefficient P p j (inverseY x) := by
    rw [extractedCoefficient,ite_eq_right hYpos.ne',ite_eq_right hY.2.ne]
  rw [corrected_even_actual_raw P p hp x hx j,←he]
  have hb := hbound j (inverseY x) (hcover _ ⟨hY.1,hY.2.le⟩)
  rw [htrace j _ ⟨hY.1,hY.2.le⟩] at hb
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hb
end WP.HigherOrder.V5
