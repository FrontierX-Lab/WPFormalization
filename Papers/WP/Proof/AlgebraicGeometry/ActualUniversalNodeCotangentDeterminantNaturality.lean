import Papers.WP.Proof.AlgebraicGeometry.ActualNativeAdjunctionLaurentResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeCotangentDeterminant
import Papers.WP.Proof.AlgebraicGeometry.NativeCotangentDeterminantTransition

/-! Natural comparisons of the determinant of the genuine nodal cotangent complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Algebra Algebra.Extension KaehlerDifferential TensorProduct
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A (R : Type) [CommRing R] (a : R) := NodeTensor.CoordinateRing R a
private abbrev P (R : Type) [CommRing R] (a : R) := actualUniversalNodeCotangentExtension R a
private abbrev E (R : Type) [CommRing R] (a : R) := actualUniversalNodeCotangentDeterminant R a

/-- An ambient lift of the identity on the actual nodal chart induces
unit determinant transition in the original nodal frames. -/
theorem actualUniversalNodeCotangentDeterminantTransition_eq_one
    (f : (P R a).Hom (P R a)) (u : (A R a)ˣ)
    (hu : (u : A R a) = nativeCotangentRelationScalar
      (actualUniversalNodeCotangentRelationFrame R a) (actualUniversalNodeCotangentRelationFrame R a) f) :
    (LinearMap.toMatrix (actualUniversalNodeCotangentBasis R a) (actualUniversalNodeCotangentBasis R a)
      (CotangentSpace.map f)).det * (↑u⁻¹ : A R a) = 1 := by
  let e := actualUniversalNodeCotangentRelationFrame R a
  let B := actualUniversalNodeCotangentBasis R a
  have h : (↑(1 : (A R a)ˣ) : A R a) = nativeCotangentRelationScalar e e (Hom.id (P R a)) := by
    simp [nativeCotangentRelationScalar]
  simpa [e, B] using nativeCotangentDeterminantTransition_eq e e B B f (Hom.id (P R a)) u 1 hu h

/-- On the genuine smooth Laurent chart the actual cotangent determinant
identifies with relative differentials through native adjunction. -/
def actualUniversalNodeCotangentDeterminantLaurentResidue (b : Bool) :
    letI := actualNodeLaurentAlgebra R a b
    LaurentPolynomial R ⊗[A R a] E R a ≃ₗ[LaurentPolynomial R] Ω[LaurentPolynomial R⁄R] := by
  letI := actualNodeLaurentAlgebra R a b
  letI := actualUniversalNodeNativeAdjunctionModule R a
  exact AlgebraTensorModule.congr (LinearEquiv.refl (LaurentPolynomial R) (LaurentPolynomial R))
    (actualUniversalNodeCotangentDeterminant_adjunctionIso R a) ≪≫ₗ
    actualNativeAdjunctionLaurentResidue R a b

/-- The actual normalized cotangent determinant gives the original signed
logarithmic residual form on the two genuine Laurent charts. -/
theorem actualUniversalNodeCotangentDeterminantLaurentResidue_frame (b : Bool) :
    letI := actualNodeLaurentAlgebra R a b
    actualUniversalNodeCotangentDeterminantLaurentResidue R a b
      (1 ⊗ₜ[A R a] actualUniversalNodeCotangentDeterminantFrame R a 1) =
        if b then -logarithmicDifferential R else logarithmicDifferential R := by
  let := actualNodeLaurentAlgebra R a b
  let := actualUniversalNodeNativeAdjunctionModule R a
  rw [actualUniversalNodeCotangentDeterminantLaurentResidue, LinearEquiv.trans_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    actualUniversalNodeCotangentDeterminant_adjunctionIso_frame]
  exact actualNativeAdjunctionLaurentResidue_generator R a b

end WP.AlgebraicGeometry.UniversalSmoothing
