import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic

/-! The weighted arrow equations between the two normalized short cubic charts. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

/-- In the chart with first coefficient one, an arrow has residual fourth-root weight
and transports the second coefficient with weight six. -/
theorem normalizedFirstChartArrow_iff (u : Rˣ) (b b' : R) :
    ((u : R) ^ 4 * (1 : R) = 1 ∧ (u : R) ^ 6 * b = b') ↔
      (u : R) ^ 4 = 1 ∧ b' = (u : R) ^ 6 * b := by
  simp only [mul_one]
  exact and_congr_right fun _ => eq_comm

/-- In the chart with second coefficient one, an arrow has residual sixth-root weight
and transports the first coefficient with weight four. -/
theorem normalizedSecondChartArrow_iff (u : Rˣ) (a a' : R) :
    ((u : R) ^ 4 * a = a' ∧ (u : R) ^ 6 * (1 : R) = 1) ↔
      (u : R) ^ 6 = 1 ∧ a' = (u : R) ^ 4 * a := by
  simp only [mul_one]
  exact and_comm.trans (and_congr_right fun _ => eq_comm)

private theorem weighted_coefficient_eq_invPow_iff (u : Rˣ) (n : ℕ) (x : R) :
    (u : R) ^ n * x = 1 ↔ x = (↑u⁻¹ : R) ^ n := by
  constructor
  · intro h
    have hu := congrArg (fun z : R => (↑u⁻¹ : R) ^ n * z) h
    rwa [← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul, mul_one] at hu
  · intro h
    rw [h, ← mul_pow, u.mul_inv, one_pow]

/-- The mixed overlap from `(1,b)` to `(a',1)` has one invertible parameter.
Its source and target coefficients are the inverse sixth power and the fourth power. -/
theorem normalizedFirstToSecondChartArrow_iff (u : Rˣ) (b a' : R) :
    ((u : R) ^ 4 * (1 : R) = a' ∧ (u : R) ^ 6 * b = 1) ↔
      b = (↑u⁻¹ : R) ^ 6 ∧ a' = (u : R) ^ 4 := by
  simp only [mul_one, weighted_coefficient_eq_invPow_iff]
  exact and_comm.trans (and_congr_right fun _ => eq_comm)

/-- The mixed overlap from `(a,1)` to `(1,b')` has the inverse transition. -/
theorem normalizedSecondToFirstChartArrow_iff (u : Rˣ) (a b' : R) :
    ((u : R) ^ 4 * a = 1 ∧ (u : R) ^ 6 * (1 : R) = b') ↔
      a = (↑u⁻¹ : R) ^ 4 ∧ b' = (u : R) ^ 6 := by
  simp only [mul_one, weighted_coefficient_eq_invPow_iff]
  exact and_congr_right fun _ => eq_comm

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
