import Papers.WP.Proof.Analysis.ComplexFiniteExpGevreyTwo
import Papers.WP.Proof.Analysis.GevreyOneInverse
import Papers.WP.Proof.HigherOrder.OptimalMarkedModel

/-! Single-factorial complex unit inversion and finite exponentiation.
The coefficients are the existing actual formal inverse and finiteExpComplex;
Cauchy circles have radius proportional to the inverse order. -/
noncomputable section
open Set PowerSeries
namespace WP.Analysis.V5
lemma complex_polynomial_gevrey_one_norm_bound (f : PowerSeries ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C*B^n*(n.factorial:ℝ))
    (K : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/(2*B*((K:ℝ)+1))) :
    ‖complexTruncatedSeriesPolynomial f K z‖ ≤ 2*C := by
  have ht (n : ℕ) (hn : n ∈ Finset.range (K+1)) :
      ‖PowerSeries.coeff n f*z^n‖ ≤ C*(1/(2:ℝ))^n := by
    have hnK : n ≤ K := by have hh := Finset.mem_range.mp hn; omega
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (C*B^n*(n.factorial:ℝ))*(1/(2*B*((K:ℝ)+1)))^n :=
        mul_le_mul (hf n) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
      _ ≤ (C*B^n*((K:ℝ)+1)^n)*(1/(2*B*((K:ℝ)+1)))^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (factorial_le_order_pow n K hnK) (by positivity)) (by positivity)
      _ = _ := by
        have he : B*((K:ℝ)+1)*(1/(2*B*((K:ℝ)+1))) = 1/(2:ℝ) := by field_simp
        calc _ = C*(B*((K:ℝ)+1)*(1/(2*B*((K:ℝ)+1))))^n := by simp only [mul_pow]; ring
             _ = _ := by rw [he]
  unfold complexTruncatedSeriesPolynomial
  calc
    _ ≤ ∑ n ∈ Finset.range (K+1), ‖PowerSeries.coeff n f*z^n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range (K+1), C*(1/(2:ℝ))^n := Finset.sum_le_sum ht
    _ = C*(∑ n ∈ Finset.range (K+1), (1/(2:ℝ))^n) := (Finset.mul_sum _ _ _).symm
    _ ≤ C*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hC
    _ = _ := by ring

lemma complex_polynomial_sub_const_bound (f : PowerSeries ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C*B^n*(n.factorial:ℝ))
    (K : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/(2*B*((K:ℝ)+1))) :
    ‖complexTruncatedSeriesPolynomial f K z-PowerSeries.coeff 0 f‖ ≤ 2*C*B*‖z‖ := by
  let q : ℝ := B*((K:ℝ)+1)*‖z‖
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 1/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*B*((K:ℝ)+1))).mp hz
    dsimp [q]
    nlinarith
  have he : complexTruncatedSeriesPolynomial f K z-PowerSeries.coeff 0 f =
      ∑ i ∈ Finset.range K, PowerSeries.coeff (i+1) f*z^(i+1) := by
    rw [complexTruncatedSeriesPolynomial,Finset.sum_range_succ']
    simp only [pow_zero,mul_one,add_sub_cancel_right]
  have ht (i : ℕ) (hi : i ∈ Finset.range K) :
      ‖PowerSeries.coeff (i+1) f*z^(i+1)‖ ≤ (C*B*‖z‖)*(1/(2:ℝ))^i := by
    have hiK : i < K := Finset.mem_range.mp hi
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (C*B^(i+1)*((i+1).factorial:ℝ))*‖z‖^(i+1) :=
        mul_le_mul_of_nonneg_right (hf (i+1)) (by positivity)
      _ ≤ (C*B^(i+1)*((K:ℝ)+1)^i)*‖z‖^(i+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (factorial_succ_le_order_pow i K hiK) (by positivity)) (by positivity)
      _ = (C*B*‖z‖)*q^i := by dsimp [q]; simp only [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq i) (by positivity)
  rw [he]
  calc
    _ ≤ ∑ i ∈ Finset.range K, ‖PowerSeries.coeff (i+1) f*z^(i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range K, (C*B*‖z‖)*(1/(2:ℝ))^i := Finset.sum_le_sum ht
    _ = (C*B*‖z‖)*(∑ i ∈ Finset.range K, (1/(2:ℝ))^i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (C*B*‖z‖)*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by ring

lemma complex_unit_inverse_gevrey_one_coeff_bound (f : PowerSeries ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B) (hf0 : PowerSeries.constantCoeff f = 1)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C*B^n*(n.factorial:ℝ)) (n : ℕ) :
    ‖PowerSeries.coeff n f⁻¹‖ ≤ 2*(8*(C+1)*B*Real.exp 1)^n*(n.factorial:ℝ) := by
  let R : ℝ := 1/(4*(C+1)*B*((n:ℝ)+1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hdata (z : ℂ) (hz : ‖z‖ ≤ R) :
      complexTruncatedSeriesPolynomial f n z ≠ 0 ∧
      ‖(complexTruncatedSeriesPolynomial f n z)⁻¹‖ ≤ 2 := by
    have hzB : ‖z‖ ≤ 1/(2*B*((n:ℝ)+1)) := by
      apply hz.trans
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 4*(C+1)) hB.le) (by positivity)
    have he := complex_polynomial_sub_const_bound f C B hC hB hf n z hzB
    rw [PowerSeries.coeff_zero_eq_constantCoeff,hf0] at he
    have hsmall : ‖complexTruncatedSeriesPolynomial f n z-1‖ ≤ 1/2 := by
      apply he.trans
      have hr := (le_div_iff₀ (by positivity : 0 < 4*(C+1)*B*((n:ℝ)+1))).mp hz
      have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hsize : 4*C*B ≤ 4*(C+1)*B*((n:ℝ)+1) := by
        calc _ ≤ 4*(C+1)*B := by gcongr; linarith
             _ ≤ _ := le_mul_of_one_le_right (by positivity) hn
      rw [mul_comm] at hr
      have ht := (mul_le_mul_of_nonneg_right hsize (norm_nonneg z)).trans hr
      nlinarith
    have hl : 1/2 ≤ ‖complexTruncatedSeriesPolynomial f n z‖ := by
      have ht := norm_sub_norm_le (1:ℂ) (complexTruncatedSeriesPolynomial f n z)
      rw [norm_one,norm_sub_rev] at ht
      linarith
    have hp : 0 < ‖complexTruncatedSeriesPolynomial f n z‖ := lt_of_lt_of_le (by norm_num) hl
    refine ⟨norm_pos_iff.mp hp,?_⟩
    rw [norm_inv,←one_div]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hF : DifferentiableOn ℂ (fun z => (complexTruncatedSeriesPolynomial f n z)⁻¹)
      (Metric.closedBall 0 R) := by
    intro z hz
    exact ((complexTruncatedSeriesPolynomial_analytic f n z).inv
      (hdata z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).1).differentiableAt.differentiableWithinAt
  have hc := coeff_norm_le_circle_bound (fun z => (complexTruncatedSeriesPolynomial f n z)⁻¹) R 2
    hR hF (fun z hz => (hdata z (by simpa only [Metric.mem_closedBall,dist_zero_right] using Metric.sphere_subset_closedBall hz)).2) n
  have hzero : complexTruncatedSeriesPolynomial f n 0 = 1 := by
    have hc0 := complexTruncatedSeriesPolynomial_coeff f n 0
    simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      ite_eq_left (Nat.zero_le n),PowerSeries.coeff_zero_eq_constantCoeff,hf0] using hc0
  have hcoef : WP.coeff (fun z => (complexTruncatedSeriesPolynomial f n z)⁻¹) n = PowerSeries.coeff n f⁻¹ := by
    rw [←taylor_coeff,taylor_inv (complexTruncatedSeriesPolynomial_analytic f n 0) (by rw [hzero]; exact one_ne_zero)]
    exact coeff_inv_eq_of_coeff_eq _ _ n (by
      intro i hi
      rw [taylor_coeff,complexTruncatedSeriesPolynomial_coeff,ite_eq_left hi]) n le_rfl
  rw [hcoef] at hc
  calc
    _ ≤ 2/R^n := hc
    _ = 2*(4*(C+1)*B)^n*((n:ℝ)+1)^n := by
      dsimp [R]
      rw [div_pow,one_pow,div_div_eq_mul_div,div_one,mul_pow]
      ring
    _ ≤ 2*(4*(C+1)*B)^n*((2*Real.exp 1)^n*(n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (succ_order_pow_le_exp_factorial n) (by positivity)
    _ = _ := by
      have he : 8*(C+1)*B*Real.exp 1 = (4*(C+1)*B)*(2*Real.exp 1) := by ring
      conv_rhs => rw [he,mul_pow]
      ring
end WP.Analysis.V5
