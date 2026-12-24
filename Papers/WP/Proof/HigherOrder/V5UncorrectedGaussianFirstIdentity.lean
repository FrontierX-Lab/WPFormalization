import Papers.WP.Proof.HigherOrder.FirstExtractedCorrection
import Papers.WP.Proof.Statements.V5.HigherOrder.Repr2.PoissonPoleDefinitions
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 PowerSeries

lemma uncorrected_gaussian_zero (p : ℕ) (x : ℝ) : gaussianModelCoefficient p 0 x=1 := by
  simp [gaussianModelCoefficient]

lemma numerator_two_uncorrected (P : PsiTheory) (p : ℕ) (x : ℝ) :
    PowerSeries.coeff 2 (extractionNumerator P p x)=
      markedCoefficient P p 1 (inverseY x)+gaussianModelCoefficient p 1 x := by
  simp only [extractionNumerator,coeff_mk,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Nat.reduceSub,extractionExpPolynomial_zero,markedTaylorPolynomial_zero,
    markedTaylorPolynomial_one,markedTaylorPolynomial_two,mul_zero,one_mul,mul_one,add_zero]
  rw [gaussianFunctional_add,gaussianFunctional_C]
  rfl

lemma uncorrected_first_exact_cancellation (P : PsiTheory) (p : ℕ) (Y : ℝ) :
    gaussianModelCoefficient p 1 (XR Y)+1/(12*Psi (XR Y))=
      rawExtractedCoefficient P p 1 Y-markedCoefficient P p 1 (inverseY (XR Y)) := by
  rw [rawExtractedCoefficient_one_algebra,numerator_two_uncorrected]
  ring

lemma uncorrected_poisson_quotient_first (p : ℕ) (x : ℝ) :
    uncorrectedPoissonQuotient p 1 x=gaussianModelCoefficient p 1 x+1/(12*Psi x) := by
  have hg : constantCoeff (uncorrectedGaussianSeries p x)=1 := by
    simpa only [←coeff_zero_eq_constantCoeff,uncorrectedGaussianSeries,coeff_mk] using uncorrected_gaussian_zero p x
  have hd : constantCoeff (poissonDensitySeries x)=1 := by
    change PowerSeries.coeff 0 poissonStirlingSeries/(Psi x)^0=1
    simp only [pow_zero,div_one,coeff_zero_eq_constantCoeff,poissonStirlingSeries_constant]
  rw [uncorrectedPoissonQuotient,coeff_one_mul,coeff_one_inv_unit _ hd,
    constantCoeff_inv,hd,inv_one,hg,mul_one]
  simp only [uncorrectedGaussianSeries,coeff_mk,poissonDensitySeries,poissonStirlingSeries_one]
  ring

lemma uncorrected_first_quotient_actual_coefficients (P : PsiTheory) (p : ℕ) (Y : ℝ) :
    uncorrectedPoissonQuotient p 1 (XR Y)=
      rawExtractedCoefficient P p 1 Y-markedCoefficient P p 1 (inverseY (XR Y)) := by
  rw [uncorrected_poisson_quotient_first]
  exact uncorrected_first_exact_cancellation P p Y
end WP.HigherOrder.V5
