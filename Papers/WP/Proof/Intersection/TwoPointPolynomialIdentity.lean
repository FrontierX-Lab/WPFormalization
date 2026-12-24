import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! Elementary polynomial consequences of the two-point first-KdV genus
recurrence. The differential identity is proved rather than introduced as a
new higher-KdV assumption. -/
noncomputable section
namespace WP
open Polynomial

/-- The elementary first-order differential operator governing the augmented
two-point polynomial. Its genus parameter is a real scalar. -/
def twoPointDifferentialOperator (g : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  C 2 * X * (1 + X) * derivative Q + (1 - C (6 * g + 1) * X) * Q

lemma twoPointDifferentialOperator_add (g : ℝ) (Q R : Polynomial ℝ) :
    twoPointDifferentialOperator g (Q + R) =
      twoPointDifferentialOperator g Q + twoPointDifferentialOperator g R := by
  simp only [twoPointDifferentialOperator, derivative_add]
  ring

lemma twoPointDifferentialOperator_const_mul (g c : ℝ) (Q : Polynomial ℝ) :
    twoPointDifferentialOperator g (C c * Q) = C c * twoPointDifferentialOperator g Q := by
  simp only [twoPointDifferentialOperator, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

lemma twoPointDifferentialOperator_cubic (g : ℝ) (Q : Polynomial ℝ) :
    twoPointDifferentialOperator (g + 1) ((1 + X) ^ 3 * Q) =
      (1 + X) ^ 3 * twoPointDifferentialOperator g Q := by
  simp only [twoPointDifferentialOperator, derivative_mul, derivative_pow,
    derivative_one, derivative_X, zero_add, mul_one,
    map_add, map_mul, map_ofNat]
  norm_num [Polynomial.C_ofNat]
  ring

lemma twoPointDifferentialOperator_forcing (g : ℕ) :
    C (2 * ((g : ℝ) + 1)) * (1 + X) ^ 3 * (1 - X) * (1 + X ^ 3) ^ g +
      twoPointDifferentialOperator ((g : ℝ) + 1) ((1 + X ^ 3) ^ (g + 1)) =
        C (2 * ((g : ℝ) + 1) + 1) * (1 - X) * (1 + X ^ 3) ^ (g + 1) := by
  simp only [twoPointDifferentialOperator, derivative_pow,
    derivative_one, derivative_X, zero_add, mul_one, map_add, map_mul, map_ofNat]
  norm_num [Polynomial.C_ofNat]
  rw [pow_succ]
  ring

/-- The first-order polynomial equation follows by genus induction from the
actual first-KdV recurrence, so it adds no independent integrable-system input. -/
theorem twoPoint_polynomial_differential_identity (Q : ℕ → Polynomial ℝ)
    (hzero : Q 0 = 1)
    (hrec : ∀ g : ℕ,
      C (2 * ((g : ℝ) + 1) + 1) * Q (g + 1) =
        C (2 * ((g : ℝ) + 1)) * (1 + X) ^ 3 * Q g + (1 + X ^ 3) ^ (g + 1)) :
    ∀ g : ℕ, twoPointDifferentialOperator (g : ℝ) (Q g) =
      (1 - X) * (1 + X ^ 3) ^ g := by
  intro g
  induction g with
  | zero => simp [hzero, twoPointDifferentialOperator]
  | succ g ih =>
    have h := congrArg (twoPointDifferentialOperator ((g : ℝ) + 1)) (hrec g)
    rw [twoPointDifferentialOperator_const_mul, twoPointDifferentialOperator_add,
      mul_assoc, twoPointDifferentialOperator_const_mul,
      twoPointDifferentialOperator_cubic, ih] at h
    have hf := twoPointDifferentialOperator_forcing g
    have he : C (2 * ((g : ℝ) + 1) + 1) *
        twoPointDifferentialOperator ((g : ℝ) + 1) (Q (g + 1)) =
      C (2 * ((g : ℝ) + 1) + 1) * ((1 - X) * (1 + X ^ 3) ^ (g + 1)) := by
      calc
        _ = _ := h
        _ = _ := by convert hf using 1 <;> ring
    have hc : C (2 * ((g : ℝ) + 1) + 1) ≠ (0 : Polynomial ℝ) := by
      exact Polynomial.C_ne_zero.mpr (by positivity)
    simpa only [Nat.cast_add, Nat.cast_one] using mul_left_cancel₀ hc he

end WP
