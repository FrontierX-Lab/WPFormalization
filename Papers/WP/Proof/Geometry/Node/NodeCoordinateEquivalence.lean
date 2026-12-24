import Papers.WP.Proof.Geometry.Node.NodeCoordinateKernel
import Mathlib.Analysis.Complex.Basic

/-! The genuine coordinate algebra K[X,Y]/(XY), its explicit isomorphism with
compatible polynomial branches, and the two branch and common-origin maps.
This is a ring/algebra result, not a scheme pushout or a normalization theorem.
-/
noncomputable section
namespace WP.Geometry.NodeAlgebra
open Polynomial
open scoped Polynomial.Bivariate

variable (K : Type*) [CommRing K] [IsDomain K]

abbrev CoordinateRing := K[X][Y] ⧸ nodeIdeal K

/-- The actual quotient ring, identified with compatible branch polynomials.
The inverse is induced by the explicit polynomial in `gluePolynomial`. -/
def coordinateEquiv : CoordinateRing K ≃ₐ[K] branchAlgebra K :=
  (Ideal.quotientEquivAlgOfEq K (ker_restrictBranches K).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (restrictBranches_gluePolynomial K))

@[simp] theorem coordinateEquiv_mk (f : K[X][Y]) :
    coordinateEquiv K (Ideal.Quotient.mk (nodeIdeal K) f) = restrictBranches K f := rfl

@[simp] theorem coordinateEquiv_symm_apply (p : branchAlgebra K) :
    (coordinateEquiv K).symm p = Ideal.Quotient.mk (nodeIdeal K) (gluePolynomial K p) := rfl

def xClass : CoordinateRing K := Ideal.Quotient.mk (nodeIdeal K) (innerX K)
def yClass : CoordinateRing K := Ideal.Quotient.mk (nodeIdeal K) (outerY K)

@[simp] theorem coordinateEquiv_xClass : (coordinateEquiv K (xClass K)).val = (X, 0) := by
  apply Prod.ext <;> simp [xClass, innerX]

@[simp] theorem coordinateEquiv_yClass : (coordinateEquiv K (yClass K)).val = (0, X) := by
  apply Prod.ext <;> simp [yClass, outerY, rightRestriction]

def leftBranch : CoordinateRing K →ₐ[K] K[X] :=
  ((AlgHom.fst K K[X] K[X]).comp (branchAlgebra K).val).comp (coordinateEquiv K).toAlgHom

def rightBranch : CoordinateRing K →ₐ[K] K[X] :=
  ((AlgHom.snd K K[X] K[X]).comp (branchAlgebra K).val).comp (coordinateEquiv K).toAlgHom

@[simp] theorem leftBranch_mk (f : K[X][Y]) :
    leftBranch K (Ideal.Quotient.mk (nodeIdeal K) f) = f.coeff 0 := rfl

@[simp] theorem rightBranch_mk (f : K[X][Y]) :
    rightBranch K (Ideal.Quotient.mk (nodeIdeal K) f) = rightRestriction K f := rfl

@[simp] theorem leftBranch_xClass : leftBranch K (xClass K) = X := by simp [xClass, innerX]
@[simp] theorem leftBranch_yClass : leftBranch K (yClass K) = 0 := by
  simp [yClass, outerY]
@[simp] theorem rightBranch_xClass : rightBranch K (xClass K) = 0 := by simp [xClass, innerX]
@[simp] theorem rightBranch_yClass : rightBranch K (yClass K) = X := by
  simp [yClass, outerY, rightRestriction]

/-- The common-origin map is evaluation at zero along either branch. -/
def nodeResidue : CoordinateRing K →ₐ[K] K := (atOrigin K).comp (leftBranch K)

theorem nodeResidue_eq_right (f : CoordinateRing K) :
    nodeResidue K f = atOrigin K (rightBranch K f) := (coordinateEquiv K f).property

@[simp] theorem nodeResidue_mk (f : K[X][Y]) :
    nodeResidue K (Ideal.Quotient.mk (nodeIdeal K) f) = (f.coeff 0).coeff 0 := rfl

@[simp] theorem nodeResidue_xClass : nodeResidue K (xClass K) = 0 := by
  simp [nodeResidue, AlgHom.comp_apply]

@[simp] theorem nodeResidue_yClass : nodeResidue K (yClass K) = 0 := by
  simp [nodeResidue, AlgHom.comp_apply]

theorem nodeResidue_surjective : Function.Surjective (nodeResidue K) :=
  fun c => ⟨algebraMap K (CoordinateRing K) c, (nodeResidue K).commutes c⟩

/-- The quotient by the actual common-origin kernel has residue algebra K. -/
def originQuotientEquiv :
    (CoordinateRing K ⧸ RingHom.ker (nodeResidue K).toRingHom) ≃ₐ[K] K :=
  Ideal.quotientKerAlgEquivOfSurjective (nodeResidue_surjective K)

theorem xClass_ne_zero : xClass K ≠ 0 := by
  intro h
  have he := congrArg (leftBranch K) h
  simp at he

theorem yClass_ne_zero : yClass K ≠ 0 := by
  intro h
  have he := congrArg (rightBranch K) h
  simp at he

theorem xClass_mul_yClass : xClass K * yClass K = 0 := by
  apply (coordinateEquiv K).injective
  apply Subtype.ext
  simp

/-- Specialization to the actual complex coordinate ring, with no interface parameter. -/
abbrev ComplexNodeRing := CoordinateRing ℂ

def complexCoordinateEquiv : ComplexNodeRing ≃ₐ[ℂ] branchAlgebra ℂ := coordinateEquiv ℂ

end WP.Geometry.NodeAlgebra
