import Papers.WP.Proof.HigherOrder.V5ComplexGevreyOneAlgebra
import Papers.WP.Proof.Analysis.GevreyOnePointwise

/-! The original finite exponential operation has a uniform G1 complex
coefficient bound and propagates actual real logarithmic errors on linear
order windows. -/
noncomputable section
open Set PowerSeries
namespace WP.Analysis.V5
lemma finiteExpComplex_gevrey_one_coeff_bound (f : PowerSeries ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C*B^n*(n.factorial:ℝ)) (n : ℕ) :
    ‖PowerSeries.coeff n (finiteExpComplex f)‖ ≤
      Real.exp (2*C)*(4*B*Real.exp 1)^n*(n.factorial:ℝ) := by
  let R : ℝ := 1/(2*B*((n:ℝ)+1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hfun : DifferentiableOn ℂ (fun z => Complex.exp (complexTruncatedSeriesPolynomial f n z))
      (Metric.closedBall 0 R) := by
    intro z hz
    exact ((Complex.hasDerivAt_exp _).comp z
      (complexTruncatedSeriesPolynomial_analytic f n z).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  have hcircle : ∀ z ∈ Metric.sphere (0:ℂ) R,
      ‖Complex.exp (complexTruncatedSeriesPolynomial f n z)‖ ≤ Real.exp (2*C) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using Metric.sphere_subset_closedBall hz
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr
      (complex_polynomial_gevrey_one_norm_bound f C B hC hB hf n z hzR))
  have hc := coeff_norm_le_circle_bound (fun z => Complex.exp (complexTruncatedSeriesPolynomial f n z))
    R (Real.exp (2*C)) hR hfun hcircle n
  rw [finiteExpComplex_truncated_polynomial_coeff f hf0 n n le_rfl] at hc
  calc
    _ ≤ Real.exp (2*C)/R^n := hc
    _ = Real.exp (2*C)*(2*B)^n*((n:ℝ)+1)^n := by
      dsimp [R]
      rw [div_pow,one_pow,div_div_eq_mul_div,div_one,mul_pow]
      ring
    _ ≤ Real.exp (2*C)*(2*B)^n*((2*Real.exp 1)^n*(n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (succ_order_pow_le_exp_factorial n) (by positivity)
    _ = _ := by
      have he : 4*B*Real.exp 1 = (2*B)*(2*Real.exp 1) := by ring
      conv_rhs => rw [he,mul_pow]
      ring

lemma finiteExpComplex_family_gevrey_one (Ω : Set ℂ) (f : ℂ → PowerSeries ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B)
    (hf0 : ∀ z ∈ Ω, PowerSeries.constantCoeff (f z) = 0)
    (ha : ∀ n, AnalyticOnNhd ℂ (fun z => PowerSeries.coeff n (f z)) Ω)
    (hf : ∀ n z, z ∈ Ω → ‖PowerSeries.coeff n (f z)‖ ≤ C*B^n*(n.factorial:ℝ)) :
    (∀ n, AnalyticOnNhd ℂ (fun z => PowerSeries.coeff n (finiteExpComplex (f z))) Ω) ∧
    ∀ n z, z ∈ Ω → ‖PowerSeries.coeff n (finiteExpComplex (f z))‖ ≤
      Real.exp (2*C)*(4*B*Real.exp 1)^n*(n.factorial:ℝ) := by
  refine ⟨fun n => finiteExpComplex_coeff_analyticOnNhd Ω f ha n,?_⟩
  intro n z hz
  exact finiteExpComplex_gevrey_one_coeff_bound (f z) C B hC hB (hf0 z hz) (fun i => hf i z hz) n

lemma finiteExp_gevrey_one_error_of_log_error (f : WP.HigherOrder.Series) (C B C0 B0 M : ℝ)
    (hC : 0 ≤ C) (hB : 0 < B) (hC0 : 0 ≤ C0) (hB0 : 0 ≤ B0) (hM : 2*C ≤ M)
    (hf0 : PowerSeries.constantCoeff f = 0)
    (hf : ∀ n, |PowerSeries.coeff n f| ≤ C*B^n*(n.factorial:ℝ))
    (K : ℕ) (h x : ℝ) (hh : 0 < h) (hw : 4*B*((K:ℝ)+1) ≤ h) (hx : x ≤ M)
    (herr : |x-∑ i ∈ Finset.range (K+1), PowerSeries.coeff i f/h^i| ≤
      C0*B0^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) :
    |Real.exp x-∑ i ∈ Finset.range (K+1), PowerSeries.coeff i (WP.HigherOrder.finiteExp f)/h^i| ≤
      (Real.exp M*C0+2*Real.exp (2*C))*(B0+2*B*Real.exp 1)^(K+1)*
        ((K+1).factorial:ℝ)/h^(K+1) := by
  have hpoly : (∑ i ∈ Finset.range (K+1), PowerSeries.coeff i f/h^i) ≤ M :=
    (le_abs_self _).trans ((inversePowerTruncation_abs_bound f C B hC hB hf K h hh
      (by nlinarith [Nat.cast_nonneg (α:=ℝ) K])).trans hM)
  have hexp := exp_abs_sub_le M x _ hx hpoly
  have ht := finiteExp_real_polynomial_remainder f C B hC hB hf0 hf K h hh hw
  have hb0 : B0^(K+1) ≤ (B0+2*B*Real.exp 1)^(K+1) :=
    pow_le_pow_left₀ hB0 (le_add_of_nonneg_right (by positivity)) _
  have hb1 : (2*B*Real.exp 1)^(K+1) ≤ (B0+2*B*Real.exp 1)^(K+1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hb := add_le_add (mul_le_mul_of_nonneg_left hb0 (by positivity : 0 ≤ Real.exp M*C0))
    (mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ 2*Real.exp (2*C)))
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ ((K+1).factorial:ℝ)/h^(K+1) by positivity)
  calc
    _ ≤ |Real.exp x-Real.exp (∑ i ∈ Finset.range (K+1), PowerSeries.coeff i f/h^i)|+
      |Real.exp (∑ i ∈ Finset.range (K+1), PowerSeries.coeff i f/h^i)-
        ∑ i ∈ Finset.range (K+1), PowerSeries.coeff i (WP.HigherOrder.finiteExp f)/h^i| := abs_sub_le _ _ _
    _ ≤ Real.exp M*(C0*B0^(K+1)*((K+1).factorial:ℝ)/h^(K+1))+
      2*Real.exp (2*C)*(2*B*Real.exp 1)^(K+1)*((K+1).factorial:ℝ)/h^(K+1) :=
      add_le_add (hexp.trans (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le)) ht
    _ ≤ _ := by convert hb' using 1 <;> ring
end WP.Analysis.V5
