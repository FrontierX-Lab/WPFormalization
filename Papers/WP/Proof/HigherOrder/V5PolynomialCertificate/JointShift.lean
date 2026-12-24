import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ExactCusp
import Papers.WP.Proof.HigherOrder.V5ExponentialRatioCore

/-! A whole finite family spends one joint source shift budget. Unlike the
degree-exponential C1 helper, this retains the polynomial weight S^(2n)
and exactly exp(t), with no exp(r) or geometric replacement. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open WP.HigherOrder WP.HigherOrder.V5 PowerSeries

theorem inverse_prefactor_shift_polynomial_weight_bound (r S : ℝ) (a n j : ℕ)
    (hr : 0 ≤ r) (hrj : r ≤ j) (hS : (j : ℝ) ≤ S) (han : a+n ≤ j)
    (F : WP.HigherOrder.Series) (hF : ∀ i, 0 ≤ PowerSeries.coeff i F) :
    PowerSeries.coeff n (((1-C r*PowerSeries.X : WP.HigherOrder.Series)⁻¹)^a *
      complexityShift r (PowerSeries.rescale (S^2) F)) ≤
      S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*F) := by
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have hmk : PowerSeries.mk (fun i => PowerSeries.coeff i F) = F := by ext i; simp
  have hconv := exp_series_convolution_coeff (fun i => PowerSeries.coeff i F) n
  rw [hmk] at hconv
  rw [inverse_prefactor_shift_coeff_sum, hconv, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hd := (le_abs_self (PowerSeries.coeff (n-i)
    (((1-C r*PowerSeries.X : WP.HigherOrder.Series)⁻¹)^(a+i)))).trans
    (inverse_linear_pow_coeff_normalized_all r S (a+i) (n-i) j (by omega)
      (by rw [abs_of_nonneg hr]; exact hrj) hS)
  rw [PowerSeries.coeff_rescale]
  calc
    _ ≤ ((S^2)^i*PowerSeries.coeff i F) *
        (S^(2*(n-i))/((n-i).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg (sq_nonneg S) _) (hF i))
    _ = (S^(2*i)*S^(2*(n-i)))*PowerSeries.coeff i F/((n-i).factorial : ℝ) := by
      rw [← pow_mul]
      ring
    _ = _ := by
      rw [← pow_add, show 2*i+2*(n-i)=2*n by omega]
      ring

theorem shifted_product_polynomial_weight_bound {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℂ) (F : ι → WP.HigherOrder.Series)
    (c : ι → ℂ) (a : ι → ℕ) (r S : ℝ) (n j : ℕ)
    (hr : 0 ≤ r) (hrj : r ≤ j) (hS : (j : ℝ) ≤ S)
    (han : (∑ i ∈ s, a i)+n ≤ j)
    (hc : ∀ i ∈ s, ‖c i‖ ≤ r)
    (hF : ∀ i ∈ s, ∀ k, 0 ≤ PowerSeries.coeff k (F i))
    (hf : ∀ i ∈ s, ∀ k ≤ n,
      ‖PowerSeries.coeff k (f i)‖ ≤ S^(2*k)*PowerSeries.coeff k (F i)) :
    ‖PowerSeries.coeff n (∏ i ∈ s, ComplexCanonical.complexityShift (c i) (f i)*
      ((1-C (c i)*PowerSeries.X : PowerSeries ℂ)⁻¹)^a i)‖ ≤
      S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*∏ i ∈ s, F i) := by
  have hcommon := shifted_product_common_majorant s f F c a r (S^2) n hr
    (sq_nonneg S) hc hF (by
      intro i hi k hk
      simpa only [← pow_mul] using hf i hi k hk)
  exact hcommon.trans (inverse_prefactor_shift_polynomial_weight_bound r S _ n j
    hr hrj hS han (∏ i ∈ s, F i) (coeff_prod_nonneg s F hF))

end WP.V5.PolynomialCertificate
