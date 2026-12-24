import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The finite complex product used to identify the terminal Gaussian law. -/

noncomputable section
namespace WP.Probability.SpineClassical
open Finset

lemma norm_one_add_imaginary_mul_sq (x : ℝ) : ‖1 + Complex.I*(x:ℂ)‖^2 = 1+x^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,zero_add,one_mul]
  ring

lemma norm_one_add_imaginary_mul_le (x : ℝ) : ‖1 + Complex.I*(x:ℂ)‖ ≤ Real.exp (x^2/2) := by
  apply le_of_pow_le_pow_left₀ (by omega : (2:ℕ) ≠ 0) (Real.exp_pos _).le
  rw [norm_one_add_imaginary_mul_sq,← Real.exp_nat_mul]
  convert Real.add_one_le_exp (x^2) using 1 <;> ring

lemma norm_characteristic_product_le (N : ℕ) (x : ℕ → ℝ) :
    ‖∏ i ∈ range N, (1+Complex.I*(x i:ℂ))‖ ≤ Real.exp ((∑ i ∈ range N,(x i)^2)/2) := by
  rw [norm_prod,sum_div,Real.exp_sum]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ,prod_range_succ]
    exact mul_le_mul ih (norm_one_add_imaginary_mul_le (x N)) (norm_nonneg _)
      (prod_nonneg fun i _ => (Real.exp_pos _).le)

private lemma logTaylor_three_imaginary (x : ℝ) :
    Complex.logTaylor 3 (Complex.I*(x:ℂ)) = Complex.I*(x:ℂ)+(x:ℂ)^2/2 := by
  norm_num [Complex.logTaylor,Finset.sum_range_succ,mul_pow,Complex.I_sq]

lemma characteristic_log_remainder (x : ℝ) (hx : |x| ≤ 1/2) :
    ‖Complex.log (1+Complex.I*(x:ℂ))-(Complex.I*(x:ℂ)+(x:ℂ)^2/2)‖ ≤ |x|^3 := by
  let z := Complex.I*(x:ℂ)
  have hNorm : ‖z‖ = |x| := by simp only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs]
  have hz : ‖z‖ < 1 := by rw [hNorm]; linarith
  rw [← logTaylor_three_imaginary]
  refine (Complex.norm_log_sub_logTaylor_le 2 hz).trans ?_
  have hInv : (1-‖z‖)⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ (sub_pos.mpr hz) (by norm_num)).mpr
    rw [hNorm]
    linarith
  simp only [hNorm,Nat.reduceAdd,Nat.cast_ofNat]
  rw [hNorm] at hInv
  nlinarith only [mul_le_mul_of_nonneg_left hInv (pow_nonneg (abs_nonneg x) 3),
    pow_nonneg (abs_nonneg x) 3]

/-- For a row with maximum increment at most `r`, the logarithmic error of
the characteristic product is bounded by `r` times its observed square sum. -/
theorem characteristic_product_optional_bracket_expansion (N : ℕ) (x : ℕ → ℝ) (r : ℝ)
    (hr : r ≤ 1/2) (hx : ∀ i < N, |x i| ≤ r) :
    let Q := ∑ i ∈ range N,(x i)^2
    ∃ R : ℂ, ‖R‖ ≤ r*Q ∧
      (∏ i ∈ range N,(1+Complex.I*(x i:ℂ))) =
        Complex.exp (Complex.I*(∑ i ∈ range N,(x i:ℂ))+(Q:ℂ)/2+R) := by
  intro Q
  let z (i : ℕ) := Complex.I*(x i:ℂ)
  let a (i : ℕ) := z i+(x i:ℂ)^2/2
  let e (i : ℕ) := Complex.log (1+z i)-a i
  let R := ∑ i ∈ range N,e i
  refine ⟨R,?_,?_⟩
  · apply (norm_sum_le _ _).trans
    have h (i : ℕ) (hi : i ∈ range N) : ‖e i‖ ≤ r*(x i)^2 := by
      have hi' := hx i (mem_range.mp hi)
      refine (characteristic_log_remainder (x i) (hi'.trans hr)).trans ?_
      rw [pow_succ,sq_abs,mul_comm r]
      exact mul_le_mul_of_nonneg_left hi' (sq_nonneg (x i))
    change (∑ i ∈ range N, ‖e i‖) ≤ r*(∑ i ∈ range N,(x i)^2)
    rw [mul_sum]
    exact sum_le_sum h
  · have hNE (i : ℕ) : 1+z i ≠ 0 := by
      intro he
      have h := congrArg Complex.re he
      norm_num [z,Complex.mul_re] at h
    have hA : (∑ i ∈ range N,a i) = Complex.I*(∑ i ∈ range N,(x i:ℂ))+(Q:ℂ)/2 := by
      simp only [a,z,sum_add_distrib,← Finset.mul_sum,← sum_div,Q,Complex.ofReal_sum,Complex.ofReal_pow]
    rw [← hA]
    change _ = Complex.exp ((∑ i ∈ range N,a i)+(∑ i ∈ range N,e i))
    rw [← sum_add_distrib,Complex.exp_sum]
    apply prod_congr rfl
    intro i _
    change 1+z i = Complex.exp (a i+(Complex.log (1+z i)-a i))
    have h : a i+(Complex.log (1+z i)-a i) = Complex.log (1+z i) := by ring
    rw [h,Complex.exp_log (hNE i)]

end WP.Probability.SpineClassical
