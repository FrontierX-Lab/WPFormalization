import Papers.WP.Proof.HigherOrder.V5UncorrectedGaussianFirstIdentity
import Papers.WP.Proof.Analysis.ExtractionDenominatorRegrading
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2

lemma poisson_density_series_rescale (x:ℝ) :
    poissonDensitySeries x=PowerSeries.rescale (Psi x)⁻¹ poissonStirlingSeries := by
  ext n
  simp only [poissonDensitySeries,PowerSeries.coeff_mk,PowerSeries.coeff_rescale,div_eq_mul_inv,inv_pow]
  ring

lemma uncorrected_quotient_convolution (p j:ℕ) (x:ℝ) :
    uncorrectedPoissonQuotient p j x=
      ∑ i∈Finset.range (j+1),gaussianModelCoefficient p i x*
        PowerSeries.coeff (j-i) (poissonStirlingSeries⁻¹)/(Psi x)^(j-i) := by
  rw [uncorrectedPoissonQuotient,poisson_density_series_rescale,
    ←WP.Analysis.powerSeries_rescale_inv_unit _ _ (by simp),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [uncorrectedGaussianSeries,PowerSeries.coeff_mk,PowerSeries.coeff_rescale]
  rw [div_eq_mul_inv,inv_pow]
  ring
end WP.HigherOrder.V5
