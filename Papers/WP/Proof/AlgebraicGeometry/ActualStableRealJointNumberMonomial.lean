import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberCollapse

/-! Unit monomials in the one-mark continuation and their first derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)

open Polynomial

local notation "N" => WP.dimension g 1
local notation "α" => (2 * Real.pi ^ 2)

def linearParameter : ℝ[X] := C (1/2) * Polynomial.X - C (Real.pi ^ 2)

def mono (d : ℕ) : ℝ[X] :=
  C (1 / ((2*d+1).factorial : ℝ)) * linearParameter ^ d

theorem mono_degree (d : ℕ) : (mono d).natDegree ≤ d := by
  have he : linearParameter.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))
      (by rw [natDegree_C]; omega))
  unfold mono
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left d he).trans (Nat.mul_one d).le

theorem mono_length (d : ℕ) (x : ℝ) :
    (mono d).eval ((α) + x^2/2) = x^(2*d) / ((4 : ℝ)^d * (2*d+1).factorial) := by
  have he : linearParameter.eval ((α) + x^2/2) = x^2/4 := by
    rw [linearParameter, eval_sub, eval_mul, eval_C, eval_X, eval_C]
    ring
  rw [mono, eval_mul, eval_C, eval_pow, he, div_pow, pow_mul]
  ring

theorem mono_zero (d : ℕ) : (mono d).eval 0 = valueWeight d := by
  rw [mono, eval_mul, eval_C, eval_pow, linearParameter, eval_sub, eval_mul, eval_C,
    eval_X, eval_C, valueWeight]
  ring

theorem mono_slope (d : ℕ) :
    4 * (derivative (mono d)).eval 0 =
      if 1 ≤ d then (iteratedDeriv d WP.X 0).re * r 0 ^ (d-1) /
        (a 0 * oddFactorial d) else 0 := by
  cases d with
  | zero => simp [mono]
  | succ j =>
    have ho : (oddFactorial (j+1) : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero _
    have ht : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [mono, derivative_C_mul, derivative_pow, linearParameter, map_sub, derivative_C_mul,
      derivative_X, derivative_C, mul_one, sub_zero, eval_mul, eval_C, eval_mul, eval_C,
      eval_mul, eval_C, eval_pow, eval_sub, eval_mul, eval_X, mul_zero, eval_C,
      zero_sub, Nat.add_sub_cancel, ite_eq_left (by omega), real_jet, r_zero_parameter,
      a_zero, even_scale, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (2:ℝ) j,
      div_pow, ← neg_one_mul (Real.pi ^ 2), mul_pow]
    field_simp
    norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
