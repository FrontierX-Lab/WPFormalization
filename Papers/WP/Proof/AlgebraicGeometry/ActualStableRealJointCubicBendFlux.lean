import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentOriented

/-! Polynomial expansion of the oriented flux along a single curvature direction. -/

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
local notation "W" => actualRealContinuousWedge

/-- Polynomial for the transgression paired with a linear functional. -/
def bendPoly (Q T : Alt d 2) (θ : Alt d 1) :
    (j : ℕ) → (Alt d (2 * j + 1) →L[ℝ] ℝ) → Polynomial ℝ
  | 0, L => C (L (transgress Q 0 θ 0))
  | j + 1, L =>
    let Y : Alt d (2 * j + 1) →L[ℝ] Alt d 2 →L[ℝ] Alt d (2 * j + 1 + 2) := W _ _
    bendPoly Q T θ j (L.comp (Y.flip Q)) +
      Polynomial.X * bendPoly Q T θ j (L.comp (Y.flip T)) +
      C (L (W (2 * (j + 1)) 1 (power Q (j + 1)) θ))

theorem bendPoly_degree (Q T : Alt d 2) (θ : Alt d 1) (j : ℕ)
    (L : Alt d (2 * j + 1) →L[ℝ] ℝ) :
    (bendPoly Q T θ j L).natDegree ≤ j := by
  induction j with
  | zero => simp [bendPoly]
  | succ j ih =>
    rw [bendPoly]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le (Nat.le_succ_of_le (ih _))
      (natDegree_mul_le.trans ?_))
    rw [natDegree_X, add_comm]
    exact Nat.succ_le_succ (ih _)

theorem bendPoly_eval (Q T : Alt d 2) (θ : Alt d 1) (j : ℕ)
    (L : Alt d (2 * j + 1) →L[ℝ] ℝ) (a : ℝ) :
    (bendPoly Q T θ j L).eval a = L (transgress Q (a • T) θ j) := by
  induction j with
  | zero =>
    rw [bendPoly, eval_C]
    rfl
  | succ j ih =>
    rw [bendPoly, eval_add, eval_add, eval_mul, eval_X, eval_C, ih, ih, transgress,
      _root_.map_add, _root_.map_add, map_smul, _root_.map_add, map_smul, smul_eq_mul]
    rfl

/-- Pair a transgression against a normal covector, with the volume normalization. -/
def bendPair (ξ : RealModel (d + 1) →L[ℝ] ℝ) : Alt (d + 1) (2 * d + 1) →L[ℝ] ℝ :=
  let V := RealModel (d + 1)
  let R := Alt (d + 1) (2 * d + 1)
  let Y := ContinuousLinearMap.smulRightL ℝ V R ξ
  let L := alternatizeUncurryFinCLM (n := 2 * d + 1) ℝ V ℝ
  let e := Pi.basisFun ℝ (Fin (2 * d + 1 + 1))
  let w := ContinuousAlternatingMap.apply ℝ V ℝ e
  (((d + 1).factorial : ℝ)⁻¹) • (w.comp (L.comp Y))

theorem bendPair_apply (Q T : Alt (d + 1) 2) (θ : Alt (d + 1) 1)
    (ξ : RealModel (d + 1) →L[ℝ] ℝ) :
    bendPair ξ (transgress Q T θ d) = flux Q T θ ξ := by
  rw [flux_succ, bendPair, _root_.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

def bendPolynomial (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) : Polynomial ℝ := by
  cases d with
  | zero => exact 0
  | succ j => exact bendPoly Q T θ j (bendPair ξ)

theorem bendPolynomial_eval (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (a : ℝ) :
    (bendPolynomial Q T θ ξ).eval a = flux Q (a • T) θ ξ := by
  cases d with
  | zero => exact eval_zero
  | succ j =>
    change (bendPoly Q T θ j (bendPair ξ)).eval a = _
    rw [bendPoly_eval, bendPair_apply]

/-- The coefficient of order `k + 1` when angle and curvature are scaled together. -/
def bendCoeff (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (k : ℕ) : ℝ :=
  (bendPolynomial Q T θ ξ).coeff k

theorem bendCoeff_zero (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    bendCoeff Q T θ ξ 0 = flux Q 0 θ ξ := by
  rw [bendCoeff, coeff_zero_eq_eval_zero, bendPolynomial_eval, zero_smul]

theorem bend_flux (Q T : Alt d 2) (θ : Alt d 1) (ξ : E →L[ℝ] ℝ) (a : ℝ) :
    flux Q (a • T) (a • θ) ξ =
      ∑ k ∈ Finset.range d, a ^ (k + 1) * bendCoeff Q T θ ξ k := by
  cases d with
  | zero => simp [flux]
  | succ j =>
    have h : (bendPolynomial Q T θ ξ).natDegree < j + 1 :=
      Nat.lt_succ_of_le (bendPoly_degree Q T θ j (bendPair ξ))
    rw [flux_angle_smul, ← bendPolynomial_eval, eval_eq_sum_range' h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bendCoeff, pow_succ]
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
