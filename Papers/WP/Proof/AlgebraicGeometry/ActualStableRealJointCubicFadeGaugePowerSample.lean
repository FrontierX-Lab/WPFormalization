import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendShift

/-! Recover every curvature coefficient from closed stationary fluxes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory ContinuousAlternatingMap
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree Polynomial
variable {d : ℕ}
local notation "E" => RealModel d

def stationaryWeight (j : ℕ) (i : Fin (d + 1)) : ℝ :=
  (Lagrange.basis Finset.univ node i).coeff j / (j + 1 : ℝ)

theorem bendCoeff_stationary (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (j : ℕ) :
    bendCoeff Q T θ ξ j = ∑ i : Fin (d + 1),
      stationaryWeight j i * flux (Q + node i • T) 0 θ ξ := by
  let p := Polynomial.X * bendPolynomial Q T θ ξ
  have h : p.derivative.natDegree ≤ d := by
    refine (natDegree_derivative_le p).trans ?_
    have hb : (bendPolynomial Q T θ ξ).natDegree ≤ d := by
      cases d with
      | zero => exact (natDegree_zero (R := ℝ)).le
      | succ k => exact Nat.le_succ_of_le (bendPoly_degree Q T θ k (bendPair ξ))
    have ht : p.natDegree ≤ 1 + d := natDegree_mul_le.trans
      (add_le_add (natDegree_X (R := ℝ)).le hb)
    omega
  have hv : Set.InjOn (node (d := d)) (↑(Finset.univ : Finset (Fin (d + 1)))) := by
    intro i _ k _ he
    exact Fin.ext (Nat.cast_injective (R := ℝ) he)
  have hh : p.derivative.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le h)
  have he := congrArg (fun q : Polynomial ℝ => q.coeff j) (Lagrange.eq_interpolate hv hh)
  simp only [p, coeff_derivative, coeff_X_mul, Lagrange.interpolate_apply, finsetSum_coeff,
    coeff_C_mul, bendPolynomial_derivative] at he
  rw [bendCoeff, ← mul_div_cancel_right₀ ((bendPolynomial Q T θ ξ).coeff j)
    (by positivity : (j + 1 : ℝ) ≠ 0), he,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stationaryWeight, div_mul_eq_mul_div, mul_comm]

theorem bendCoeff_angle_sub (Q T : Alt d 2) (θ η : Alt d 1) (ξ : E →L[ℝ] ℝ) (j : ℕ)
    (u v : ℝ) :
    bendCoeff Q T (u • θ - v • η) ξ j =
      u * bendCoeff Q T θ ξ j - v * bendCoeff Q T η ξ j := by
  simp only [bendCoeff_stationary, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flux_sub, flux_angle_smul]
  ring

theorem bendCoeff_normal_zero (Q T : Alt d 2) (θ : Alt d 1) (j : ℕ) :
    bendCoeff Q T θ 0 j = 0 := by
  simp only [bendCoeff_stationary, flux_zero, mul_zero, Finset.sum_const_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
