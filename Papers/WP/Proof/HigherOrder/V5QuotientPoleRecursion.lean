import Papers.WP.Proof.HigherOrder.V5PoissonQuotientConvolution
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 PowerSeries

lemma uncorrected_quotient_zero (p:ℕ) (x:ℝ) : uncorrectedPoissonQuotient p 0 x=1 := by
  rw [uncorrected_quotient_convolution]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
    uncorrected_gaussian_zero,coeff_zero_eq_constantCoeff,constantCoeff_inv,
    poissonStirlingSeries_constant,inv_one,one_mul,pow_zero,div_one]

lemma uncorrected_gaussian_quotient_convolution (p j:ℕ) (x:ℝ) :
    gaussianModelCoefficient p j x=
      ∑ i∈Finset.range (j+1),uncorrectedPoissonQuotient p i x*
        PowerSeries.coeff (j-i) poissonStirlingSeries/(Psi x)^(j-i) := by
  have hd:constantCoeff (poissonDensitySeries x)≠0 := by
    change PowerSeries.coeff 0 poissonStirlingSeries/(Psi x)^0≠0
    simp only [pow_zero,div_one,coeff_zero_eq_constantCoeff,poissonStirlingSeries_constant]
    norm_num
  have he:(uncorrectedGaussianSeries p x*(poissonDensitySeries x)⁻¹)*poissonDensitySeries x=
      uncorrectedGaussianSeries p x := by
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ hd,mul_one]
  have hc := congrArg (PowerSeries.coeff j) he.symm
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have he0:PowerSeries.coeff j (uncorrectedGaussianSeries p x)=gaussianModelCoefficient p j x := by
    rw [uncorrectedGaussianSeries,PowerSeries.coeff_mk]
  rw [he0] at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro i _
  simp only [poissonDensitySeries,PowerSeries.coeff_mk,uncorrectedPoissonQuotient]
  ring

lemma uncorrected_quotient_successor (p k:ℕ) (x:ℝ) :
    uncorrectedPoissonQuotient p (k+1) x=
      gaussianModelCoefficient p (k+1) x-PowerSeries.coeff (k+1) poissonStirlingSeries/(Psi x)^(k+1)-
        ∑ i∈Finset.range k,uncorrectedPoissonQuotient p (i+1) x*
          PowerSeries.coeff (k+1-(i+1)) poissonStirlingSeries/(Psi x)^(k+1-(i+1)) := by
  have he := uncorrected_gaussian_quotient_convolution p (k+1) x
  rw [Finset.sum_range_succ,Finset.sum_range_succ'] at he
  simp only [Nat.sub_zero,uncorrected_quotient_zero,one_mul,Nat.sub_self,
    coeff_zero_eq_constantCoeff,poissonStirlingSeries_constant,mul_one,pow_zero,div_one] at he
  linear_combination -he
end WP.HigherOrder.V5
