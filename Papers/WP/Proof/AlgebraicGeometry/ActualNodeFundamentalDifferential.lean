import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalNodeNativeAdjunction
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeCoefficientBaseChange
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Opposite

/-! The intrinsic relative differential of the actual node maps to its native adjunction line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open Polynomial KaehlerDifferential WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev Q := DualNumber (A R a)

local instance nodeCommRing : CommRing (A R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

local instance nodeDualNumberCommRing : CommRing (Q R a) :=
  inferInstanceAs (CommRing (DualNumber (NodeTensor.CoordinateRing R a)))

local instance nodeDualNumberAlgebra : Algebra R (Q R a) :=
  inferInstanceAs (Algebra R (DualNumber (NodeTensor.CoordinateRing R a)))
private abbrev x : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R)
private abbrev y : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R)

private def sqX : Q R a := ⟨x R a, x R a⟩
private def sqY : Q R a := ⟨y R a, -y R a⟩

private theorem sq_relation : sqX R a * sqY R a = algebraMap R (Q R a) a := by
  apply TrivSqZeroExt.ext
  · exact NodeTensor.coordinate_relation R a
  · rw [DualNumber.snd_mul]
    change x R a * (-y R a) + x R a * y R a = 0
    ring

private def squareZeroLift : A R a →ₐ[R] Q R a :=
  Ideal.Quotient.liftₐ (NodeTensor.equationIdeal R a) (Polynomial.aevalAeval (sqX R a) (sqY R a)) (by
    change Ideal.span {NodeTensor.equation R a} ≤ RingHom.ker
      (Polynomial.aevalAeval (sqX R a) (sqY R a)).toRingHom
    rw [Ideal.span_le]
    rintro _ ⟨rfl⟩
    change Polynomial.aevalAeval (sqX R a) (sqY R a) (NodeTensor.equation R a) = 0
    rw [NodeTensor.equation, map_sub, map_mul]
    change Polynomial.aevalAeval (sqX R a) (sqY R a) (C X) *
      Polynomial.aevalAeval (sqX R a) (sqY R a) Y -
        Polynomial.aevalAeval (sqX R a) (sqY R a) (algebraMap R R[X][Y] a) = 0
    rw [Polynomial.aevalAeval_X, Polynomial.aevalAeval_Y, AlgHom.commutes, sq_relation, sub_self])

private theorem squareZeroLift_x : squareZeroLift R a (x R a) = sqX R a :=
  Polynomial.aevalAeval_X _ _

private theorem squareZeroLift_y : squareZeroLift R a (y R a) = sqY R a :=
  Polynomial.aevalAeval_Y _ _

private theorem squareZeroLift_fst (z : A R a) : (squareZeroLift R a z).fst = z := by
  let p : A R a →+* A R a := ((TrivSqZeroExt.fstHom R (A R a) (A R a)).comp (squareZeroLift R a)).toRingHom
  have h : p = RingHom.id (A R a) := by
    apply NodeTensor.coordinateRingHom_ext (D := A R a) a (p := p) (q := RingHom.id (A R a))
    · intro r
      rw [NodeTensor.coefficientHom_eq_algebraMap]
      exact ((TrivSqZeroExt.fstHom R _ _).comp (squareZeroLift R a)).commutes r
    · change (squareZeroLift R a (x R a)).fst = x R a
      rw [squareZeroLift_x]
      rfl
    · change (squareZeroLift R a (y R a)).fst = y R a
      rw [squareZeroLift_y]
      rfl
  exact RingHom.congr_fun h z

/-- The intrinsic logarithmic derivation on the original quotient sends
its first coordinate to itself and its second to its negative. -/
def actualNodeLogDerivation : Derivation R (A R a) (A R a) where
  toFun z := (squareZeroLift R a z).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r z := by
    change (squareZeroLift R a (r • z)).snd = r • (squareZeroLift R a z).snd
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [map_mul, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl', DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  map_one_eq_zero' := by change (squareZeroLift R a 1).snd = 0; rw [map_one]; rfl
  leibniz' x y := by
    change (squareZeroLift R a (x * y)).snd = x * (squareZeroLift R a y).snd + y * (squareZeroLift R a x).snd
    rw [map_mul, DualNumber.snd_mul, squareZeroLift_fst, squareZeroLift_fst,
      mul_comm (squareZeroLift R a x).snd y]

/-- The intrinsic original Kähler module maps to the native ambient
adjunction Ext group through the logarithmic relative derivation. -/
def actualNodeFundamentalDifferential :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    Ω[A R a⁄R] →ₗ[A R a] actualUniversalNodeNativeAdjunction R a := by
  letI := actualUniversalNodeNativeAdjunctionModule R a
  exact (actualUniversalNodeNativeAdjunctionFrame R a).toLinearMap.comp (actualNodeLogDerivation R a).liftKaehlerDifferential

/-- The first original differential is the coordinate times the normalized
native frame. -/
theorem actualNodeFundamentalDifferential_D_X :
    actualNodeFundamentalDifferential R a (D R (A R a) (x R a)) =
      actualUniversalNodeNativeAdjunctionFrame R a (x R a) := by
  rw [actualNodeFundamentalDifferential, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  change (actualUniversalNodeNativeAdjunctionFrame R a) ((squareZeroLift R a (x R a)).snd) = _
  rw [squareZeroLift_x]
  rfl

/-- The second original differential is the negative coordinate times the
same native frame. -/
theorem actualNodeFundamentalDifferential_D_Y :
    actualNodeFundamentalDifferential R a (D R (A R a) (y R a)) =
      actualUniversalNodeNativeAdjunctionFrame R a (-y R a) := by
  rw [actualNodeFundamentalDifferential, LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  change (actualUniversalNodeNativeAdjunctionFrame R a) ((squareZeroLift R a (y R a)).snd) = _
  rw [squareZeroLift_y]
  rfl

end WP.AlgebraicGeometry.UniversalSmoothing
