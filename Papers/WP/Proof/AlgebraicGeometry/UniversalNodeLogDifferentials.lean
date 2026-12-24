import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLaurentCoordinates
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! Compatibility of the two actual residue forms on the smooth overlap of the universal node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra KaehlerDifferential
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing
namespace NodeTensor

variable (R : Type*) [CommRing R] (a : R)

private def nodeX : CoordinateRing R a := Ideal.Quotient.mk _ (innerX R)
private def nodeY : CoordinateRing R a := Ideal.Quotient.mk _ (outerY R)

private def overlapParameter : CoordinateRing R a :=
  Ideal.Quotient.mk (equationIdeal R a) (C (C a))

/-- The actual intersection of the two smooth Laurent charts is obtained
by inverting the original smoothing parameter. -/
abbrev SmoothOverlap := Localization.Away (overlapParameter R a)

private def inOverlap (z : CoordinateRing R a) : SmoothOverlap R a :=
  (inferInstance : Algebra (CoordinateRing R a) (SmoothOverlap R a)).algebraMap.toFun z

private def overlapX : SmoothOverlap R a := inOverlap R a (nodeX R a)
private def overlapY : SmoothOverlap R a := inOverlap R a (nodeY R a)

private theorem overlapXY : overlapX R a * overlapY R a = algebraMap R (SmoothOverlap R a) a := by
  have hMul : inOverlap R a (nodeX R a * nodeY R a) = overlapX R a * overlapY R a :=
    (inferInstance : Algebra (CoordinateRing R a) (SmoothOverlap R a)).algebraMap.map_mul'
      (nodeX R a) (nodeY R a)
  rw [← hMul]
  rw [IsScalarTower.algebraMap_apply R (CoordinateRing R a) (SmoothOverlap R a)]
  exact congrArg (inOverlap R a) (coordinate_relation R a)

private theorem overlapXY_isUnit : IsUnit (overlapX R a * overlapY R a) := by
  rw [overlapXY, IsScalarTower.algebraMap_apply R (CoordinateRing R a) (SmoothOverlap R a)]
  exact IsLocalization.Away.algebraMap_isUnit (S := SmoothOverlap R a) (overlapParameter R a)

/-- The first original node coordinate is invertible on the actual overlap. -/
def nodeOverlapXUnit : (SmoothOverlap R a)ˣ :=
  (isUnit_of_mul_isUnit_left (overlapXY_isUnit R a)).unit

/-- The second original node coordinate is invertible on the actual overlap. -/
def nodeOverlapYUnit : (SmoothOverlap R a)ˣ :=
  (isUnit_of_mul_isUnit_right (overlapXY_isUnit R a)).unit

/-- The two actual logarithmic coefficient forms agree with the sign
forced by adjunction, over every original coefficient ring. -/
theorem nodeOverlap_logDifferential_eq :
    (↑((nodeOverlapXUnit R a)⁻¹) : SmoothOverlap R a) •
        D R (SmoothOverlap R a) (nodeOverlapXUnit R a : SmoothOverlap R a) =
      -((↑((nodeOverlapYUnit R a)⁻¹) : SmoothOverlap R a) •
        D R (SmoothOverlap R a) (nodeOverlapYUnit R a : SmoothOverlap R a)) := by
  let B := SmoothOverlap R a
  let x := nodeOverlapXUnit R a
  let y := nodeOverlapYUnit R a
  have hX : (x : B) = overlapX R a := (isUnit_of_mul_isUnit_left (overlapXY_isUnit R a)).unit_spec
  have hY : (y : B) = overlapY R a := (isUnit_of_mul_isUnit_right (overlapXY_isUnit R a)).unit_spec
  have hxy : (x : B) * (y : B) = algebraMap R B a := by
    rw [hX, hY, overlapXY]
  have hd : (x : B) • D R B (y : B) + (y : B) • D R B (x : B) = 0 := by
    rw [← (D R B).leibniz, hxy, (D R B).map_algebraMap]
  have hx : (↑((x * y)⁻¹) : B) * (x : B) = (↑(y⁻¹) : B) := by
    exact congrArg (fun z : Bˣ => (z : B))
      (show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
  have hy : (↑((x * y)⁻¹) : B) * (y : B) = (↑(x⁻¹) : B) := by
    exact congrArg (fun z : Bˣ => (z : B))
      (show (x * y)⁻¹ * y = x⁻¹ by rw [mul_comm x y, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
  have hsum := congrArg (fun η : Ω[B⁄R] => (↑((x * y)⁻¹) : B) • η) hd
  rw [smul_add, smul_smul, smul_smul, hx, hy, smul_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

end NodeTensor
end WP.AlgebraicGeometry.UniversalSmoothing
