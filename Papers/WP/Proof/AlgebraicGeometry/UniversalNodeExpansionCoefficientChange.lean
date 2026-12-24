import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpansion

/-! Coefficient base change of the marking and contraction on the actual expansion charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

open NodeTensor

universe u
variable {B C : Type u} [CommRing B] [CommRing C]

private abbrev xCoord (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (innerX B)
private abbrev yCoord (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (outerY B)

variable (f : B →+* C) (s t : B)

/-- Coefficient change of the original marked node, retaining the marked coordinates. -/
def originalCoefficientChange : OriginalRing s t →+* OriginalRing (f s) (f t) :=
  coefficientChangeAt f (s * t) (f s * f t) (map_mul f s t)

/-- The original coefficient-change square of the marked nodal chart is Cartesian. -/
theorem originalCoefficientChange_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (originalCoefficientChange f s t)))
      (Spec.map (CommRingCat.ofHom (S := CoordinateRing C (f s * f t)) (coefficientHom (f s * f t))))
      (Spec.map (CommRingCat.ofHom (S := CoordinateRing B (s * t)) (coefficientHom (s * t))))
      (Spec.map (CommRingCat.ofHom f)) :=
  coefficientChangeAt_isPullback f (s * t) (f s * f t) (map_mul f s t)

private theorem contractLeft_x :
    contractLeft s t (xCoord (s * t)) = coefficientHom t s * xCoord t := by
  change Polynomial.aevalAeval (coefficientHom t s * xCoord t) (yCoord t) (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem contractLeft_y : contractLeft s t (yCoord (s * t)) = yCoord t := by
  change Polynomial.aevalAeval (coefficientHom t s * xCoord t) (yCoord t) (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

private theorem contractRight_x : contractRight s t (xCoord (s * t)) = xCoord s := by
  change Polynomial.aevalAeval (xCoord s) (coefficientHom s t * yCoord s) (innerX B) = _
  exact Polynomial.aevalAeval_X _ _

private theorem contractRight_y :
    contractRight s t (yCoord (s * t)) = coefficientHom s t * yCoord s := by
  change Polynomial.aevalAeval (xCoord s) (coefficientHom s t * yCoord s) (outerY B) = _
  exact Polynomial.aevalAeval_Y _ _

private theorem contractLeft_coeff (c : B) :
    contractLeft s t (coefficientHom (s * t) c) = coefficientHom t c :=
  (contractLeft s t).commutes c

private theorem contractRight_coeff (c : B) :
    contractRight s t (coefficientHom (s * t) c) = coefficientHom s c :=
  (contractRight s t).commutes c

/-- The actual left affine contraction commutes with arbitrary coefficient base change. -/
theorem contractLeft_coefficientChange :
    (contractLeft (f s) (f t)).toRingHom.comp (originalCoefficientChange f s t) =
      (coefficientChange f t).comp (contractLeft s t).toRingHom := by
  apply coordinateRingHom_ext (D := CoordinateRing C (f t)) (s * t)
  · intro b
    change contractLeft (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (coefficientHom (s * t) b)) =
      coefficientChange f t (contractLeft s t (coefficientHom (s * t) b))
    rw [coefficientChangeAt_coeff, contractLeft_coeff, contractLeft_coeff, coefficientChange_coeff]
  · change contractLeft (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (xCoord (s * t))) =
      coefficientChange f t (contractLeft s t (xCoord (s * t)))
    rw [coefficientChangeAt_x, contractLeft_x, contractLeft_x, map_mul, coefficientChange_coeff, coefficientChange_x]
  · change contractLeft (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (yCoord (s * t))) =
      coefficientChange f t (contractLeft s t (yCoord (s * t)))
    rw [coefficientChangeAt_y, contractLeft_y, contractLeft_y, coefficientChange_y]

/-- The actual right affine contraction commutes with arbitrary coefficient base change. -/
theorem contractRight_coefficientChange :
    (contractRight (f s) (f t)).toRingHom.comp (originalCoefficientChange f s t) =
      (coefficientChange f s).comp (contractRight s t).toRingHom := by
  apply coordinateRingHom_ext (D := CoordinateRing C (f s)) (s * t)
  · intro b
    change contractRight (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (coefficientHom (s * t) b)) =
      coefficientChange f s (contractRight s t (coefficientHom (s * t) b))
    rw [coefficientChangeAt_coeff, contractRight_coeff, contractRight_coeff, coefficientChange_coeff]
  · change contractRight (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (xCoord (s * t))) =
      coefficientChange f s (contractRight s t (xCoord (s * t)))
    rw [coefficientChangeAt_x, contractRight_x, contractRight_x, coefficientChange_x]
  · change contractRight (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (yCoord (s * t))) =
      coefficientChange f s (contractRight s t (yCoord (s * t)))
    rw [coefficientChangeAt_y, contractRight_y, contractRight_y, map_mul, coefficientChange_coeff, coefficientChange_y]

/-- The original section is the actual base change of the chosen marking. -/
theorem originalMark_coefficientChange :
    (originalMark (f s) (f t)).toRingHom.comp (originalCoefficientChange f s t) =
      f.comp (originalMark s t).toRingHom := by
  apply coordinateRingHom_ext (s * t)
  · intro b
    change originalMark (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (coefficientHom (s * t) b)) =
      f (originalMark s t (coefficientHom (s * t) b))
    rw [coefficientChangeAt_coeff, coefficientHom_eq_algebraMap, coefficientHom_eq_algebraMap,
      AlgHom.commutes, AlgHom.commutes]
    rfl
  · change originalMark (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (xCoord (s * t))) =
      f (originalMark s t (xCoord (s * t)))
    rw [coefficientChangeAt_x]
    change Polynomial.aevalAeval (f s) (f t) (innerX C) = f (Polynomial.aevalAeval s t (innerX B))
    rw [innerX, innerX, Polynomial.aevalAeval_X, Polynomial.aevalAeval_X]
  · change originalMark (f s) (f t) (coefficientChangeAt f (s * t) (f s * f t) _ (yCoord (s * t))) =
      f (originalMark s t (yCoord (s * t)))
    rw [coefficientChangeAt_y]
    change Polynomial.aevalAeval (f s) (f t) (outerY C) = f (Polynomial.aevalAeval s t (outerY B))
    rw [outerY, outerY, Polynomial.aevalAeval_Y, Polynomial.aevalAeval_Y]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
