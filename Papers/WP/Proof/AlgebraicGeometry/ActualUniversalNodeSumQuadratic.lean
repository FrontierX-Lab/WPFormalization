import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange
import Mathlib.RingTheory.AdjoinRoot

/-! The actual universal nodal equation is finite monogenic under the
sum of its two original branch coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := CoordinateRing R a
private abbrev x := Ideal.Quotient.mk (equationIdeal R a) (innerX R)
private abbrev y := Ideal.Quotient.mk (equationIdeal R a) (outerY R)

/-- The monic quadratic in the original first coordinate over the sum coordinate. -/
def actualUniversalNodeSumEquation : (Polynomial R)[X] :=
  X ^ 2 - (C (X : Polynomial R) * X - C (C a))

/-- The quadratic presentation uses a genuine monic equation. -/
theorem actualUniversalNodeSumEquation_monic : (actualUniversalNodeSumEquation R a).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_sub_le _ _)
  exact max_lt
    (lt_of_le_of_lt (degree_C_mul_X_le _) (by decide))
    (lt_of_le_of_lt degree_C_le (by decide))

/-- Actual ground projection for the nodal affine quotient, through the
sum of its two original coordinates. -/
def actualUniversalNodeSumCoordinate : Polynomial R →+* A R a :=
  Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a)

private abbrev B := AdjoinRoot (actualUniversalNodeSumEquation R a)
private abbrev α := AdjoinRoot.root (actualUniversalNodeSumEquation R a)
private abbrev s := algebraMap (Polynomial R) (B R a) (X : Polynomial R)

private theorem fromRoot (R : Type) [CommRing R] (a : R) :
    (actualUniversalNodeSumEquation R a).eval₂ (actualUniversalNodeSumCoordinate R a) (x R a) =
      0 := by
  simp only [actualUniversalNodeSumEquation, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X]
  have hr := coordinate_relation R a
  change x R a * y R a = coefficientHom a a at hr
  have hs : actualUniversalNodeSumCoordinate R a (X : Polynomial R) = x R a + y R a := by
    exact eval₂_X (coefficientHom a) (x R a + y R a)
  have hc : actualUniversalNodeSumCoordinate R a (C a) = coefficientHom a a :=
    eval₂_C (coefficientHom a) (x R a + y R a)
  rw [hs, hc, ← hr]
  ring

private def toNode : B R a →+* A R a :=
  AdjoinRoot.lift (actualUniversalNodeSumCoordinate R a) (x R a) (fromRoot R a)

private theorem rootRelation : α R a * (s R a - α R a) =
    algebraMap (Polynomial R) (B R a) (C a) := by
  have h : (actualUniversalNodeSumEquation R a).eval₂
      (algebraMap (Polynomial R) (B R a)) (α R a) = 0 := by
    change aeval (α R a) (actualUniversalNodeSumEquation R a) = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [actualUniversalNodeSumEquation, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, eval₂_X] at h
  change α R a ^ 2 - (s R a * α R a - algebraMap (Polynomial R) (B R a) (C a)) = 0 at h
  linear_combination -h

private abbrev c : R →+* B R a :=
  (algebraMap (Polynomial R) (B R a)).comp Polynomial.C

private def toMonic : A R a →+* B R a :=
  Ideal.Quotient.lift (equationIdeal R a)
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (c R a) (α R a)) (s R a - α R a))
    (by
      intro z hz
      have H : equationIdeal R a ≤ RingHom.ker
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (c R a) (α R a))
            (s R a - α R a)) := by
        rw [equationIdeal, Ideal.span_le]
        rintro _ ⟨rfl⟩
        change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (c R a) (α R a)) (s R a - α R a)
          (equation R a) = 0
        rw [equation, map_sub, map_mul]
        simp [innerX, outerY, rootRelation]
      exact H hz)

@[simp] private theorem toNode_root : toNode R a (α R a) = x R a :=
  AdjoinRoot.lift_root _

@[simp] private theorem toNode_ground (t : Polynomial R) :
    toNode R a (algebraMap (Polynomial R) (B R a) t) = actualUniversalNodeSumCoordinate R a t :=
  AdjoinRoot.lift_of _

@[simp] private theorem toMonic_x : toMonic R a (x R a) = α R a := by simp [toMonic, innerX]
@[simp] private theorem toMonic_y : toMonic R a (y R a) = s R a - α R a := by simp [toMonic, outerY]
@[simp] private theorem toMonic_coeff (r : R) :
    toMonic R a (coefficientHom a r) = c R a r := by simp [toMonic, coefficientHom]

private theorem toMonic_ground (t : Polynomial R) :
    toMonic R a (actualUniversalNodeSumCoordinate R a t) =
      algebraMap (Polynomial R) (B R a) t := by
  have h : (toMonic R a).comp (actualUniversalNodeSumCoordinate R a) =
      algebraMap (Polynomial R) (B R a) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change toMonic R a (Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a) (C r)) = _
      rw [coe_eval₂RingHom, eval₂_C, toMonic_coeff]
    · change toMonic R a (Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a) X) = _
      rw [coe_eval₂RingHom, eval₂_X, map_add, toMonic_x, toMonic_y]
      abel
  exact DFunLike.congr_fun h t

private theorem toNode_toMonic : (toNode R a).comp (toMonic R a) = RingHom.id (A R a) := by
  apply NodeTensor.coordinateRingHom_ext a
  · intro r
    change toNode R a (toMonic R a (coefficientHom a r)) = coefficientHom a r
    rw [toMonic_coeff]
    change toNode R a (algebraMap (Polynomial R) (B R a) (C r)) = _
    rw [toNode_ground]
    exact eval₂_C (coefficientHom a) (x R a + y R a)
  · exact (congrArg (toNode R a) (toMonic_x R a)).trans (toNode_root R a)
  · change toNode R a (toMonic R a (y R a)) = y R a
    rw [toMonic_y, map_sub, toNode_ground, toNode_root]
    change (Polynomial.eval₂RingHom (coefficientHom a) (x R a + y R a) X) - x R a = _
    rw [coe_eval₂RingHom, eval₂_X]
    abel

private theorem toMonic_toNode : (toMonic R a).comp (toNode R a) = RingHom.id (B R a) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro t
    change toMonic R a (toNode R a (algebraMap (Polynomial R) (B R a) t)) =
      algebraMap (Polynomial R) (B R a) t
    rw [toNode_ground, toMonic_ground]
  · exact (congrArg (toMonic R a) (toNode_root R a)).trans (toMonic_x R a)

/-- The two actual coordinate rings coincide via the original first coordinate
and the sum of the two branch coordinates. -/
def actualUniversalNodeSumQuadraticEquiv : A R a ≃+* B R a where
  toFun := fun z => toMonic R a z
  invFun := fun z => toNode R a z
  left_inv := fun z => DFunLike.congr_fun (toNode_toMonic R a) z
  right_inv := fun z => DFunLike.congr_fun (toMonic_toNode R a) z
  map_add' := (toMonic R a).map_add
  map_mul' := (toMonic R a).map_mul

/-- The equivalence is over the actual sum coordinate, including all
polynomials on the original affine target. -/
theorem actualUniversalNodeSumQuadraticEquiv_ground (t : Polynomial R) :
    actualUniversalNodeSumQuadraticEquiv R a (actualUniversalNodeSumCoordinate R a t) =
      algebraMap (Polynomial R) (B R a) t :=
  toMonic_ground R a t

/-- The monic root is exactly the original first node coordinate. -/
theorem actualUniversalNodeSumQuadraticEquiv_root :
    (actualUniversalNodeSumQuadraticEquiv R a).symm
      (AdjoinRoot.root (actualUniversalNodeSumEquation R a)) =
      Ideal.Quotient.mk (equationIdeal R a) (innerX R) :=
  toNode_root R a

end WP.AlgebraicGeometry.UniversalSmoothing
