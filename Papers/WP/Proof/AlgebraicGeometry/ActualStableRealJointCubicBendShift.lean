import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendFlux

/-! Translation of the flux coefficients along the curvature line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d

theorem bendPolynomial_shift (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (m : ℝ) :
    Polynomial.X * bendPolynomial (Q + m • T) T θ ξ =
      (∑ j ∈ Finset.range d, (Polynomial.X + C m) ^ (j + 1) * C (bendCoeff Q T θ ξ j)) -
        C (flux Q (m • T) (m • θ) ξ) := by
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_X, bendPolynomial_eval, ← flux_angle_smul, eval_sub, eval_C,
    eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
  rw [← bend_flux]
  simpa only [neg_smul, sub_neg_eq_add, neg_neg] using segment_split Q T θ ξ (-m) t

theorem bendCoeff_shift (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (m : ℝ) (k : ℕ) :
    bendCoeff (Q + m • T) T θ ξ k =
      ∑ j ∈ Finset.range d, ((j + 1).choose (k + 1) : ℝ) * m ^ (j - k) *
        bendCoeff Q T θ ξ j := by
  rw [bendCoeff, ← coeff_X_mul, bendPolynomial_shift, coeff_sub,
    coeff_C_of_ne_zero (Nat.succ_ne_zero _), sub_zero, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul_C, coeff_X_add_C_pow, Nat.add_sub_add_right, mul_comm (m ^ _)]

theorem bendCoeff_shift_one (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (m : ℝ) :
    bendCoeff (Q + m • T) T θ ξ 1 =
      ∑ k ∈ Finset.range d, ((k + 1) * k / 2 : ℝ) * m ^ (k - 1) *
        bendCoeff Q T θ ξ k := by
  rw [bendCoeff_shift]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
