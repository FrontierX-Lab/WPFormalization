import Papers.WP.Proof.Geometry.Node.NodeSmoothingZeroFiber
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Polynomial.Ideal

/-! Synchronized, scoped scalar structures for the actual tensor product
K[X,Y] ⊗[K[T]] K, using T ↦ XY on the left and T ↦ 0 on the right.
The scoped instances prevent the usual polynomial coefficient action from
being silently substituted for the smoothing parameter action.
-/
noncomputable section
namespace WP.Geometry.NodeBaseChange
open Polynomial NodeAlgebra NodeSmoothing
open scoped Polynomial.Bivariate TensorProduct

variable (K : Type*) [CommRing K]

scoped instance (priority := 2000) parameterAlgebra : Algebra K[X] K[X][Y] :=
  (parameterMap K).toRingHom.toAlgebra

scoped instance (priority := 2000) parameterModule : Module K[X] K[X][Y] :=
  (parameterMap K).toRingHom.toAlgebra.toModule

scoped instance (priority := 2000) parameterSMul : SMul K[X] K[X][Y] :=
  (parameterMap K).toRingHom.toAlgebra.toSMul

scoped instance (priority := 2000) originAlgebra : Algebra K[X] K :=
  (atOrigin K).toRingHom.toAlgebra

scoped instance (priority := 2000) originModule : Module K[X] K :=
  (atOrigin K).toRingHom.toAlgebra.toModule

scoped instance (priority := 2000) originSMul : SMul K[X] K :=
  (atOrigin K).toRingHom.toAlgebra.toSMul

open scoped WP.Geometry.NodeBaseChange

@[simp] theorem parameter_algebraMap (p : K[X]) :
    algebraMap K[X] K[X][Y] p = parameterMap K p := rfl

@[simp] theorem origin_algebraMap (p : K[X]) : algebraMap K[X] K p = p.coeff 0 := rfl

scoped instance parameterTower : IsScalarTower K K[X] K[X][Y] :=
  IsScalarTower.of_algebraMap_eq (fun c => (parameterMap K).commutes c |>.symm)

scoped instance originTower : IsScalarTower K K[X] K :=
  IsScalarTower.of_algebraMap_eq (fun c => (atOrigin K).commutes c |>.symm)

def originIdeal : Ideal K[X] := Ideal.span {X}

theorem ker_origin : RingHom.ker (Algebra.ofId K[X] K).toRingHom = originIdeal K :=
  Polynomial.ker_constantCoeff

/-- K itself, with T acting as zero, is the actual base quotient K[T]/(T). -/
def originQuotientEquiv : (K[X] ⧸ originIdeal K) ≃ₐ[K[X]] K :=
  (Ideal.quotientEquivAlgOfEq K[X] (ker_origin K).symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := Algebra.ofId K[X] K)
      (g := Polynomial.C) (by intro c; change (atOrigin K) (C c) = c; simp))

@[simp] theorem originQuotientEquiv_mk (p : K[X]) :
    originQuotientEquiv K (Ideal.Quotient.mk (originIdeal K) p) = p.coeff 0 := rfl

@[simp] theorem originQuotientEquiv_symm (c : K) :
    (originQuotientEquiv K).symm c = Ideal.Quotient.mk (originIdeal K) (C c) := rfl

theorem map_originIdeal : (originIdeal K).map (algebraMap K[X] K[X][Y]) = nodeIdeal K := by
  simp [originIdeal, Ideal.map_span, Set.image_singleton, nodeIdeal]

end WP.Geometry.NodeBaseChange
