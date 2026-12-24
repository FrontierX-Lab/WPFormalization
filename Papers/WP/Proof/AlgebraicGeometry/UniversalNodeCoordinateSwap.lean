import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! Exchanging the axes of the actual affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

variable {B : Type*} [CommRing B] (a : B)

private theorem swap_equationIdeal :
    equationIdeal B a = (equationIdeal B a).map (Polynomial.Bivariate.swap (R := B)).toRingHom := by
  have h : Polynomial.Bivariate.swap (equation B a) = equation B a := by
    rw [equation, map_sub, map_mul, innerX, outerY, Polynomial.Bivariate.swap_X,
      Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C_C, mul_comm]
  rw [equationIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {equation B a} = Ideal.span {Polynomial.Bivariate.swap (equation B a)}
  rw [h]

/-- The actual node's coordinate exchange, induced by the bivariate algebra automorphism. -/
def coordinateRingSwap : CoordinateRing B a ≃ₐ[B] CoordinateRing B a :=
  Ideal.quotientEquivAlg (equationIdeal B a) (equationIdeal B a) Polynomial.Bivariate.swap (swap_equationIdeal a)

theorem coordinateRingSwap_mk (p : B[X][Y]) :
    coordinateRingSwap a (Ideal.Quotient.mk (equationIdeal B a) p) =
      Ideal.Quotient.mk (equationIdeal B a) (Polynomial.Bivariate.swap p) := rfl

theorem coordinateRingSwap_x :
    coordinateRingSwap a (Ideal.Quotient.mk (equationIdeal B a) (innerX B)) =
      Ideal.Quotient.mk (equationIdeal B a) (outerY B) := by
  rw [coordinateRingSwap_mk, innerX, outerY, Polynomial.Bivariate.swap_X]

theorem coordinateRingSwap_y :
    coordinateRingSwap a (Ideal.Quotient.mk (equationIdeal B a) (outerY B)) =
      Ideal.Quotient.mk (equationIdeal B a) (innerX B) := by
  rw [coordinateRingSwap_mk, innerX, outerY, Polynomial.Bivariate.swap_Y]

theorem coordinateRingSwap_coeff (c : B) :
    coordinateRingSwap a (coefficientHom a c) = coefficientHom a c := (coordinateRingSwap a).commutes c

end WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
