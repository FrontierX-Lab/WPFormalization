import Mathlib.NumberTheory.ZetaValues

/-! The centered Bernoulli expansion has no higher odd coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Finset

theorem bernoulli_half (n : ℕ) :
    (Polynomial.bernoulli (2*n+1)).eval (1/2) = 0 := by
  have h := Polynomial.bernoulli_eval_one_sub (2*n+1) (1/2)
  rw [show (1:ℚ) - 1/2 = 1/2 by norm_num, Odd.neg_one_pow (show Odd (2*n+1)
    from ⟨n,rfl⟩)] at h
  linarith

theorem bernoulli_sum (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range (2*n+1+1), ((2:ℚ) - 2^i) * bernoulli i * (2*n+1).choose i = 0 := by
  have h := bernoulli_half n
  have h' := Polynomial.bernoulli_eval_one (2*n+1)
  rw [bernoulli'_eq_zero_of_odd ⟨n,rfl⟩ (by omega)] at h'
  rw [Polynomial.bernoulli,Polynomial.eval_finsetSum] at h h'
  have he : (2:ℚ) * (∑ i ∈ range (2*n+1+1),
      (Polynomial.monomial (2*n+1-i) (bernoulli i * (2*n+1).choose i)).eval 1) -
      2^(2*n+1) * (∑ i ∈ range (2*n+1+1),
      (Polynomial.monomial (2*n+1-i) (bernoulli i * (2*n+1).choose i)).eval (1/2)) = 0 := by
    rw [h,h',mul_zero,mul_zero,sub_zero]
  rw [mul_sum,mul_sum,← sum_sub_distrib] at he
  refine Eq.trans (sum_congr rfl fun i hi => ?_) he
  have hh := mem_range.mp hi
  rw [Polynomial.eval_monomial,Polynomial.eval_monomial,one_pow,div_pow,one_pow]
  have hpow : (2:ℚ)^(2*n+1) = 2^i * 2^(2*n+1-i) :=
    by rw [← pow_add,show i + (2*n+1-i) = 2*n+1 by omega]
  rw [hpow]
  field_simp

theorem sum_even (f : ℕ → ℚ) (n : ℕ) (hf : ∀ j, f (2 * j + 1) = 0) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, f (2 * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,hf,add_zero,sum_range_succ,ih,sum_range_succ]

theorem even_bernoulli_sum (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range (n+1), ((2:ℝ) - 2^(2*i)) * bernoulli (2*i) * (2*n+1).choose (2*i) = 0 := by
  have h := bernoulli_sum n hn
  rw [show 2*n+1+1 = 2*(n+1) by omega,sum_even] at h
  · exact_mod_cast h
  intro j
  rcases j with _|j
  · norm_num
  rw [bernoulli_eq_zero_of_odd ⟨j+1,rfl⟩ (by omega),mul_zero,zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
