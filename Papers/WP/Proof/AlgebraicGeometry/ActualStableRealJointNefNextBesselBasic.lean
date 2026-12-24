import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowOriginal

/-! Formal spherical Bessel series, adjacent quotients and the renewal kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def b (r : ℕ) : ℝ := Real.pi ^ 2 / ((2 * (r : ℝ) + 3) * (2 * r + 5))

def K (r : ℕ) : PowerSeries ℝ :=
  mk fun j => (-(Real.pi ^ 2 / 2)) ^ j * oddFactorial r /
    ((j.factorial : ℝ) * oddFactorial (r + j))

def P (r : ℕ) := K (r + 1) * (K r)⁻¹

def D := 1 - K 0 * (K 2)⁻¹

def A := K 2 * (K 0)⁻¹

def d (j : ℕ) := cf j D

theorem b_pos (r : ℕ) : 0 < b r := by
  unfold b
  positivity

theorem odd_pos (n : ℕ) : 0 < (oddFactorial n : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero n))

theorem K_coeff (r j : ℕ) :
    cf j (K r) = (-(Real.pi ^ 2 / 2)) ^ j * oddFactorial r /
      ((j.factorial : ℝ) * oddFactorial (r + j)) := coeff_mk _ _

theorem K_base (n : ℕ) : cf n (K 0) = realCoeff (barK 0) n := by
  rw [K_coeff, kernel_rational, rationalKernel, show oddFactorial 0 = 1 by decide, zero_add]
  push_cast
  rw [← neg_one_mul (Real.pi ^ 2 / 2), mul_pow]
  ring

theorem K_zero (r : ℕ) : cf 0 (K r) = 1 := by
  rw [K_coeff]
  simpa using div_self (odd_pos r).ne'

theorem K_constant (r : ℕ) : constantCoeff (K r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, K_zero]

theorem K_mul_inv (r : ℕ) : K r * (K r)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [K_constant]; exact one_ne_zero)

theorem K_inv_mul (r : ℕ) : (K r)⁻¹ * K r = 1 := by
  rw [mul_comm, K_mul_inv]

theorem P_mul (r : ℕ) : P r * K r = K (r + 1) := by
  rw [P, mul_assoc, K_inv_mul, mul_one]

theorem P_zero (r : ℕ) : cf 0 (P r) = 1 := by
  have he := congrArg constantCoeff (P_mul r)
  rw [map_mul, K_constant, K_constant, mul_one] at he
  exact (coeff_zero_eq_constantCoeff_apply _).trans he

theorem K_differential (r j : ℕ) :
    ((j : ℝ) + 1) * cf (j + 1) (K r) =
      -(Real.pi ^ 2 / 2) / (2 * (r : ℝ) + 3) * cf j (K (r + 1)) := by
  rw [K_coeff, K_coeff, Nat.factorial_succ, oddFactorial_succ r, pow_succ,
    show r + (j + 1) = r + 1 + j by omega]
  push_cast
  have := odd_pos (r + 1 + j)
  field_simp

theorem K_adjacent (r j : ℕ) :
    cf (j + 1) (K r) = cf (j + 1) (K (r + 1)) - b r * cf j (K (r + 2)) := by
  rw [K_coeff, K_coeff, K_coeff, b, Nat.factorial_succ, pow_succ,
    show r + 1 + (j + 1) = r + 2 + j by omega,
    show r + 2 + j = r + (j + 1) + 1 by omega, oddFactorial_succ (r + (j + 1)),
    oddFactorial_succ (r + 1), oddFactorial_succ r]
  push_cast
  have := odd_pos (r + (j + 1))
  field_simp
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
