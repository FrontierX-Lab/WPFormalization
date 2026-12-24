import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeCotangentComplex
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange

/-! Coefficient change of the actual nodal cotangent presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open Algebra Algebra.Extension KaehlerDifferential MvPolynomial
open WP.Geometry.ConicNativeExt WP.Geometry.HypersurfaceExt WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (a : R)

private abbrev A (R : Type) [CommRing R] (a : R) := NodeTensor.CoordinateRing R a
private abbrev a' := algebraMap R T a
private abbrev A' := A T (a' R T a)
private abbrev P (R : Type) [CommRing R] (a : R) := actualUniversalNodeCotangentExtension R a

private theorem ambient_coordinate_read (z : ambientRing R) :
    actualUniversalNodeAmbientToCoordinate R a z =
      Ideal.Quotient.mk (NodeTensor.equationIdeal R a) ((Polynomial.Bivariate.equivMvPolynomial R).symm z) := rfl

private def coefficientMap : A R a →+* A' R T a :=
  NodeTensor.coefficientChange (algebraMap R T) a

/-- The scalar structure from the literal Cartesian change of coefficients
of the original nodal affine scheme. -/
@[instance_reducible] def actualUniversalNodeCotangentCoefficientAlgebra :
    Algebra (A R a) (A' R T a) :=
  RingHom.toAlgebra (R := A R a) (S := A' R T a) (coefficientMap R T a)

attribute [local instance] actualUniversalNodeCotangentCoefficientAlgebra

local instance coordinateCoefficientTower : IsScalarTower R (A R a) (A' R T a) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := A R a) (A := A' R T a) fun x =>
    (NodeTensor.coefficientChange_coeff (algebraMap R T) a x).symm

local instance changedGroundTower : IsScalarTower R T (A' R T a) :=
  IsScalarTower.of_algebraMap_eq' (R := R) (S := T) (A := A' R T a) rfl

private theorem polynomialCoefficientSquare :
    (actualUniversalNodeAmbientToCoordinate T (a' R T a)).toRingHom.comp (MvPolynomial.map (algebraMap R T)) =
      (coefficientMap R T a).comp (actualUniversalNodeAmbientToCoordinate R a).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change actualUniversalNodeAmbientToCoordinate T (a' R T a)
      (MvPolynomial.map (algebraMap R T) (MvPolynomial.C x)) =
      coefficientMap R T a (actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.C x))
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, AlgHom.commutes]
    exact (NodeTensor.coefficientChange_coeff (algebraMap R T) a x).symm
  · intro i
    change actualUniversalNodeAmbientToCoordinate T (a' R T a)
      (MvPolynomial.map (algebraMap R T) (MvPolynomial.X i)) =
      coefficientMap R T a (actualUniversalNodeAmbientToCoordinate R a (MvPolynomial.X i))
    rw [MvPolynomial.map_X, ambient_coordinate_read, ambient_coordinate_read]
    fin_cases i
    · change Ideal.Quotient.mk _ ((Polynomial.Bivariate.equivMvPolynomial T).symm (MvPolynomial.X 0)) =
          coefficientMap R T a
            (Ideal.Quotient.mk _ ((Polynomial.Bivariate.equivMvPolynomial R).symm (MvPolynomial.X 0)))
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_0, Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
      exact (NodeTensor.coefficientChange_x (algebraMap R T) a).symm
    · change Ideal.Quotient.mk _ ((Polynomial.Bivariate.equivMvPolynomial T).symm (MvPolynomial.X 1)) =
          coefficientMap R T a
            (Ideal.Quotient.mk _ ((Polynomial.Bivariate.equivMvPolynomial R).symm (MvPolynomial.X 1)))
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_X_1, Polynomial.Bivariate.equivMvPolynomial_symm_X_1]
      exact (NodeTensor.coefficientChange_y (algebraMap R T) a).symm

/-- The morphism of native cotangent presentations is the genuine
coefficient substitution in the ambient polynomial ring. -/
def actualUniversalNodeCotangentCoefficientHom : (P R a).Hom (P T (a' R T a)) where
  toRingHom := MvPolynomial.map (algebraMap R T)
  toRingHom_algebraMap x := MvPolynomial.map_C _ x
  algebraMap_toRingHom x := by
    change actualUniversalNodeAmbientToCoordinate T (a' R T a) (MvPolynomial.map (algebraMap R T) x) =
      coefficientMap R T a (actualUniversalNodeAmbientToCoordinate R a x)
    exact RingHom.congr_fun (polynomialCoefficientSquare R T a) x

/-- Genuine coefficient change carries the nodal relation in the native
conormal to the changed nodal relation. -/
theorem actualUniversalNodeCotangentCoefficientHom_relation :
    Cotangent.map (actualUniversalNodeCotangentCoefficientHom R T a)
      (actualUniversalNodeRelationCotangent R a) = actualUniversalNodeRelationCotangent T (a' R T a) := by
  rw [actualUniversalNodeRelationCotangent, Cotangent.map_mk, actualUniversalNodeRelationCotangent]
  congr 1
  apply Subtype.ext
  change MvPolynomial.map (algebraMap R T) (zEquation R a) = zEquation T (a' R T a)
  simp [zEquation]

private theorem coefficientHom_basis_of_generators {C S D U : Type}
    [CommRing C] [CommRing S] [CommRing D] [CommRing U] [Algebra C S] [Algebra D U]
    [Algebra C D] [Algebra S U] [Algebra C U] [IsScalarTower C D U]
    (G : Generators C S (Fin 2)) (H : Generators D U (Fin 2))
    (f : G.toExtension.Hom H.toExtension) (i : Fin 2)
    (hf : f.toRingHom (MvPolynomial.X i) = MvPolynomial.X i) :
    CotangentSpace.map f (G.cotangentSpaceBasis i) = H.cotangentSpaceBasis i := by
  rw [G.cotangentSpaceBasis_apply, H.cotangentSpaceBasis_apply]
  calc
    _ = (algebraMap S U 1) ⊗ₜ[H.toExtension.Ring] KaehlerDifferential.D D H.toExtension.Ring (f.toAlgHom (MvPolynomial.X i)) :=
      CotangentSpace.map_tmul f 1 (MvPolynomial.X i)
    _ = _ := by
      rw [map_one, Hom.toAlgHom_apply, hf]
      rfl

/-- Both original ordered differentials are preserved by the actual
coefficient-change morphism on the native ambient cotangent space. -/
theorem actualUniversalNodeCotangentCoefficientHom_basis (i : Fin 2) :
    CotangentSpace.map (actualUniversalNodeCotangentCoefficientHom R T a)
      (actualUniversalNodeCotangentBasis R a i) = actualUniversalNodeCotangentBasis T (a' R T a) i :=
  coefficientHom_basis_of_generators (actualUniversalNodeCotangentGenerators R a)
    (actualUniversalNodeCotangentGenerators T (a' R T a))
    (actualUniversalNodeCotangentCoefficientHom R T a) i (MvPolynomial.map_X _ _)

/-- The actual Jacobian column commutes with coefficient substitution via
the canonical map of the native two-term cotangent complexes. -/
theorem actualUniversalNodeCotangentCoefficientHom_complex :
    CotangentSpace.map (actualUniversalNodeCotangentCoefficientHom R T a)
      ((P R a).cotangentComplex (actualUniversalNodeRelationCotangent R a)) =
    (P T (a' R T a)).cotangentComplex (actualUniversalNodeRelationCotangent T (a' R T a)) := by
  rw [CotangentSpace.map_cotangentComplex, actualUniversalNodeCotangentCoefficientHom_relation]

end WP.AlgebraicGeometry.UniversalSmoothing
