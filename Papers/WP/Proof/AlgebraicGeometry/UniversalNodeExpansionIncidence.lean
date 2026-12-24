import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpansion

/-! Affine incidence charts for the projective presentation of the universal node expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B]

private def xCoord (a : B) : NodeTensor.CoordinateRing B a :=
  Ideal.Quotient.mk (NodeTensor.equationIdeal B a) (innerX B)

private def yCoord (a : B) : NodeTensor.CoordinateRing B a :=
  Ideal.Quotient.mk (NodeTensor.equationIdeal B a) (outerY B)

private theorem surjective_of_coordinates {A : Type*} [instA : CommSemiring A] [Algebra B A]
    {a : B} (f : A →ₐ[B] NodeTensor.CoordinateRing B a) {p q : A}
    (hp : f p = xCoord a) (hq : f q = yCoord a) : Function.Surjective f := by
  have h : f.comp (Polynomial.aevalAeval p q) =
      Ideal.Quotient.mkₐ B (NodeTensor.equationIdeal B a) := by
    apply (Polynomial.aevalAevalEquiv B (NodeTensor.CoordinateRing B a)).symm.injective
    apply Prod.ext
    · change f (Polynomial.aevalAeval p q (C X)) = xCoord a
      rw [Polynomial.aevalAeval_X]
      exact hp
    · change f (Polynomial.aevalAeval p q Y) = yCoord a
      rw [Polynomial.aevalAeval_Y]
      exact hq
  intro z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Polynomial.aevalAeval p q r, (AlgHom.congr_fun h r).trans hr⟩

variable (u v : B)

/-- The ordinary `S=1` incidence-chart map in the actual affine projective-line chart. -/
def leftIncidenceMap : Polynomial (OriginalRing u v) →ₐ[B] LeftChart v where
  __ := Polynomial.eval₂RingHom (contractLeft u v).toRingHom (xCoord v)
  commutes' b := (Polynomial.eval₂_C _ _).trans ((contractLeft u v).commutes b)

/-- The ordinary `T=1` incidence-chart map in the actual affine projective-line chart. -/
def rightIncidenceMap : Polynomial (OriginalRing u v) →ₐ[B] RightChart u where
  __ := Polynomial.eval₂RingHom (contractRight u v).toRingHom (yCoord u)
  commutes' b := (Polynomial.eval₂_C _ _).trans ((contractRight u v).commutes b)

@[simp] theorem leftIncidenceMap_C (a : OriginalRing u v) :
    leftIncidenceMap u v (Polynomial.C a) = contractLeft u v a := Polynomial.eval₂_C _ _

@[simp] theorem rightIncidenceMap_C (a : OriginalRing u v) :
    rightIncidenceMap u v (Polynomial.C a) = contractRight u v a := Polynomial.eval₂_C _ _

@[simp] theorem leftIncidenceMap_X :
    leftIncidenceMap u v Polynomial.X = branchCoordinate v false := Polynomial.eval₂_X _ _

@[simp] theorem rightIncidenceMap_X :
    rightIncidenceMap u v Polynomial.X = branchCoordinate u true := Polynomial.eval₂_X _ _

theorem overlapMap_branchValue (a : B) (right : Bool) :
    overlapMap a right (branchCoordinate a right) =
      LaurentPolynomial.T (if right then -1 else 1) := by
  cases right
  · change NodeLaurent.coordinateMap B a false (xCoord a) = LaurentPolynomial.T 1
    simp [xCoord, NodeLaurent.xValue]
  · change Polynomial.aevalAeval _ _ (outerY B) = LaurentPolynomial.T (-1)
    exact Polynomial.aevalAeval_Y _ _

/-- The actual left affine map for the incidence immersion is a ring quotient. -/
theorem leftIncidenceMap_surjective : Function.Surjective (leftIncidenceMap u v) := by
  let : CommRing (OriginalRing u v) :=
    inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))
  apply surjective_of_coordinates (B := B) (a := v) (A := Polynomial (OriginalRing u v))
    (instA := inferInstance) (leftIncidenceMap u v)
    (p := Polynomial.X) (q := Polynomial.C (yCoord (u * v)))
  · exact Polynomial.eval₂_X _ _
  · rw [leftIncidenceMap_C]
    exact Polynomial.aevalAeval_Y _ _

/-- The actual right affine map for the incidence immersion is a ring quotient. -/
theorem rightIncidenceMap_surjective : Function.Surjective (rightIncidenceMap u v) := by
  let : CommRing (OriginalRing u v) :=
    inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))
  apply surjective_of_coordinates (B := B) (a := u) (A := Polynomial (OriginalRing u v))
    (instA := inferInstance) (rightIncidenceMap u v)
    (p := Polynomial.C (xCoord (u * v))) (q := Polynomial.X)
  · rw [rightIncidenceMap_C]
    exact Polynomial.aevalAeval_X _ _
  · exact Polynomial.eval₂_X _ _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
