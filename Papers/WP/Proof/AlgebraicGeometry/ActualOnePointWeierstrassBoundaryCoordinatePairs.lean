import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The common-node standard étale presentations with the original nonzero boundary parameter. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type*} [CommRing R]

/-- The two branch coordinates on a centered original short cubic have zero product. -/
theorem actualBoundaryNode_branchProduct (d u y v : R)
    (hv : v ^ 2 = u + d) (hy : y ^ 2 = u ^ 2 * (u + d)) :
    (y - u * v) * (y + u * v) = 0 := by
  calc
    _ = y ^ 2 - u ^ 2 * v ^ 2 := by ring
    _ = 0 := by rw [hy, hv, sub_self]

/-- The actual cubic readout recovers the centered curve coordinates from the two
split branch coordinates and their common original root. -/
theorem actualBoundaryNode_inverseCoordinates (d r s v c : R) (hTwo : 2 * c = 1)
    (hBranches : r * s = 0) (hRoot : v ^ 3 - d * v = (s - r) * c) :
    let u := v ^ 2 - d
    let y := (r + s) * c
    v ^ 2 = u + d ∧ y ^ 2 = u ^ 2 * (u + d) ∧
      y - u * v = r ∧ y + u * v = s := by
  let u := v ^ 2 - d
  let y := (r + s) * c
  have hu : v ^ 2 = u + d := by dsimp [u]; ring
  have hv : u * v = (s - r) * c := by
    calc
      u * v = v ^ 3 - d * v := by dsimp [u]; ring
      _ = _ := hRoot
  have hy : y ^ 2 = (u * v) ^ 2 := by
    rw [hv]
    dsimp [y]
    linear_combination 4 * c ^ 2 * hBranches
  change v ^ 2 = u + d ∧ y ^ 2 = u ^ 2 * (u + d) ∧ y - u * v = r ∧ y + u * v = s
  refine ⟨hu, hy.trans (by rw [mul_pow, hu]), ?_, ?_⟩
  · calc
      y - u * v = r * (2 * c) := by rw [hv]; dsimp [y]; ring
      _ = _ := by rw [hTwo, mul_one]
  · calc
      y + u * v = s * (2 * c) := by rw [hv]; dsimp [y]; ring
      _ = _ := by rw [hTwo, mul_one]

/-- The cubic presentation over the original split-node model. -/
def actualBoundaryNodeRootPolynomial (d δ : R) : Polynomial R := X ^ 3 - C d * X - C δ

theorem actualBoundaryNodeRootPolynomial_derivative (d δ : R) :
    derivative (actualBoundaryNodeRootPolynomial d δ) = C 3 * X ^ 2 - C d := by
  rw [actualBoundaryNodeRootPolynomial, derivative_sub, derivative_sub, derivative_X_pow,
    derivative_C_mul_X, derivative_C, sub_zero, Nat.cast_ofNat]

/-- The actual common chart over the split node inverts the root and the derivative. -/
def actualBoundarySplitNodePair (d δ : R) : StandardEtalePair R where
  f := actualBoundaryNodeRootPolynomial d δ
  monic_f := by
    apply monic_of_natDegree_le_of_coeff_eq_one 3
    · have h₁ : (C d * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      have h₂ : (C δ).natDegree ≤ 3 := by simp
      have h₃ : ((X : Polynomial R) ^ 3 - C d * X).natDegree ≤ 3 :=
        natDegree_sub_le_of_le (natDegree_X_pow_le 3) (h₁.trans (show (1 : ℕ) ≤ 3 by decide))
      exact natDegree_sub_le_of_le h₃ h₂
    · rw [actualBoundaryNodeRootPolynomial, coeff_sub, coeff_sub, coeff_X_pow_self,
        coeff_C_mul_X, ite_eq_right (by decide : (3 : ℕ) ≠ 1),
        coeff_C_of_ne_zero (by decide : (3 : ℕ) ≠ 0), sub_zero, sub_zero]
  g := X * derivative (actualBoundaryNodeRootPolynomial d δ)
  cond := ⟨X, 0, 1, by ring⟩

/-- Over the original centered curve the same extension is given by the quadratic
root relation and the same inverted factors. -/
def actualBoundaryCurveNodePair (d u c : R) (hTwo : 2 * c = 1) : StandardEtalePair R where
  f := X ^ 2 - C (u + d)
  monic_f := monic_X_pow_sub_C _ (by decide)
  g := X * (C 3 * X ^ 2 - C d)
  cond := ⟨C c * (C 3 * X ^ 2 - C d), 0, 1, by
    have h₂ : C (2 : R) * C c = 1 := by rw [← map_mul, hTwo, map_one]
    have hD : derivative ((X : Polynomial R) ^ 2 - C (u + d)) = C 2 * X := by
      rw [derivative_sub, derivative_X_sq, derivative_C, sub_zero]
    rw [hD, mul_zero, add_zero, pow_one]
    calc
      (C 2 * X) * (C c * (C 3 * X ^ 2 - C d)) =
        (C 2 * C c) * (X * (C 3 * X ^ 2 - C d)) := by ring
      _ = _ := by rw [h₂, one_mul]⟩

theorem actualBoundarySplitNodePair_X_relation (d δ : R) :
    (actualBoundarySplitNodePair d δ).X ^ 3 -
      algebraMap R (actualBoundarySplitNodePair d δ).Ring d * (actualBoundarySplitNodePair d δ).X =
        algebraMap R (actualBoundarySplitNodePair d δ).Ring δ := by
  apply sub_eq_zero.mp
  let P := actualBoundarySplitNodePair d δ
  have h : aeval P.X (actualBoundaryNodeRootPolynomial d δ) = 0 := P.hasMap_X.1
  simpa only [actualBoundaryNodeRootPolynomial, map_sub, map_mul, map_pow, aeval_X, aeval_C] using h

theorem actualBoundaryCurveNodePair_X_relation (d u c : R) (hTwo : 2 * c = 1) :
    (actualBoundaryCurveNodePair d u c hTwo).X ^ 2 =
      algebraMap R (actualBoundaryCurveNodePair d u c hTwo).Ring (u + d) := by
  apply sub_eq_zero.mp
  let P := actualBoundaryCurveNodePair d u c hTwo
  have h : aeval P.X (X ^ 2 - C (u + d)) = 0 := P.hasMap_X.1
  simpa only [map_sub, map_pow, aeval_X, aeval_C] using h

end WP.AlgebraicGeometry.MarkedCurves
