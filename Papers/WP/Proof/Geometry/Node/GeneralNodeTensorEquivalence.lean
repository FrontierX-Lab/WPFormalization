import Papers.WP.Proof.Geometry.Node.GeneralFieldFibreScalars
import Mathlib.RingTheory.TensorProduct.Maps

/-! Actual base change of T↦XY along an arbitrary B-algebra field L.
The forward/backward universal maps retain both coordinates and L scalars. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralNodeTensor
open Polynomial Algebra TensorProduct NodeAlgebra
open scoped TensorProduct Polynomial.Bivariate
universe u
variable (K L : Type u) [Field K] [Field L]

local instance parameterAlgebra : Algebra (Polynomial K) K[X][Y] :=
  (NodeSmoothing.parameterMap K).toRingHom.toAlgebra
local instance parameterModule : Module (Polynomial K) K[X][Y] :=
  (NodeSmoothing.parameterMap K).toRingHom.toAlgebra.toModule
local instance parameterSMul : SMul (Polynomial K) K[X][Y] :=
  (NodeSmoothing.parameterMap K).toRingHom.toAlgebra.toSMul

section Algebra
variable [Algebra (Polynomial K) L]

abbrev value : L := algebraMap (Polynomial K) L X
abbrev QuotientRing := Hyperbola.CoordinateRing L (value K L)
abbrev LeftTensor := L ⊗[Polynomial K] K[X][Y]


def toQuotient : K[X][Y] →+* QuotientRing K L :=
  (Ideal.Quotient.mk (Hyperbola.equationIdeal L (value K L))).comp
    (GeneralFieldFibre.coefficientPlaneMap K L (algebraMap (Polynomial K) L))

@[simp] theorem toQuotient_inner : toQuotient K L (innerX K) =
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (value K L)) (innerX L) := by
  simp only [toQuotient, RingHom.comp_apply, GeneralFieldFibre.coefficientPlaneMap_inner]
@[simp] theorem toQuotient_outer : toQuotient K L (outerY K) =
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (value K L)) (outerY L) := by
  simp only [toQuotient, RingHom.comp_apply, GeneralFieldFibre.coefficientPlaneMap_outer]

theorem toQuotient_constant (a : K) : toQuotient K L (C (C a)) =
    algebraMap L (QuotientRing K L) (algebraMap (Polynomial K) L (C a)) := by
  rw [toQuotient, RingHom.comp_apply, GeneralFieldFibre.coefficientPlaneMap_constant]
  rfl

theorem parameter_compat : (toQuotient K L).comp (NodeSmoothing.parameterMap K).toRingHom =
    algebraMap (Polynomial K) (QuotientRing K L) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change toQuotient K L (NodeSmoothing.parameterMap K (C a)) = _
    have hc : NodeSmoothing.parameterMap K (C a) = C (C a) :=
      (NodeSmoothing.parameterMap K).commutes a
    rw [hc, toQuotient_constant]
    rfl
  · change toQuotient K L (NodeSmoothing.parameterMap K X) = _
    rw [NodeSmoothing.parameterMap_X, map_mul, toQuotient_inner, toQuotient_outer]
    exact Hyperbola.coordinate_relation L (value K L)

def toQuotientAlgHom : K[X][Y] →ₐ[Polynomial K] QuotientRing K L where
  __ := toQuotient K L
  commutes' p := RingHom.congr_fun (parameter_compat K L) p

def tensorToQuotient : LeftTensor K L →ₐ[L] QuotientRing K L :=
  Algebra.TensorProduct.liftEquivRight (Polynomial K) L K[X][Y] (QuotientRing K L)
    (toQuotientAlgHom K L)

@[simp] theorem tensorToQuotient_tmul (a : L) (f : K[X][Y]) :
    tensorToQuotient K L (a ⊗ₜ[Polynomial K] f) =
      algebraMap L (QuotientRing K L) a * toQuotient K L f := by
  simp only [tensorToQuotient, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul]
  rfl

def planeToTensor : L[X][Y] →ₐ[L] LeftTensor K L where
  __ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap L (LeftTensor K L))
      (1 ⊗ₜ[Polynomial K] innerX K)) (1 ⊗ₜ[Polynomial K] outerY K)
  commutes' a := by simp

@[simp] theorem planeToTensor_inner : planeToTensor K L (innerX L) =
    1 ⊗ₜ[Polynomial K] innerX K := by simp [planeToTensor, innerX]
@[simp] theorem planeToTensor_outer : planeToTensor K L (outerY L) =
    1 ⊗ₜ[Polynomial K] outerY K := by simp [planeToTensor, outerY]

theorem tensor_relation : (1 ⊗ₜ[Polynomial K] innerX K : LeftTensor K L) *
    (1 ⊗ₜ[Polynomial K] outerY K) = algebraMap L (LeftTensor K L) (value K L) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  change (1 : L) ⊗ₜ[Polynomial K] (innerX K * outerY K) = _
  rw [← NodeSmoothing.parameterMap_X]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := Polynomial K) (A := L)
    (B := K[X][Y]) X).symm

theorem planeToTensor_equation : planeToTensor K L (Hyperbola.equation L (value K L)) = 0 := by
  rw [Hyperbola.equation, map_sub, map_mul, planeToTensor_inner, planeToTensor_outer,
    tensor_relation]
  change algebraMap L (LeftTensor K L) (value K L) -
    planeToTensor K L (algebraMap L L[X][Y] (value K L)) = 0
  rw [AlgHom.commutes, sub_self]

def quotientToTensor : QuotientRing K L →ₐ[L] LeftTensor K L :=
  Ideal.Quotient.liftₐ (Hyperbola.equationIdeal L (value K L)) (planeToTensor K L) (by
    change Hyperbola.equationIdeal L (value K L) ≤ RingHom.ker (planeToTensor K L).toRingHom
    rw [Hyperbola.equationIdeal, Ideal.span_le]
    rintro _ ⟨rfl⟩
    exact planeToTensor_equation K L)

@[simp] theorem quotientToTensor_mk (p : L[X][Y]) : quotientToTensor K L
    (Ideal.Quotient.mk (Hyperbola.equationIdeal L (value K L)) p) = planeToTensor K L p := rfl


theorem backward_forward_right (f : K[X][Y]) : quotientToTensor K L (toQuotient K L f) =
    1 ⊗ₜ[Polynomial K] f := by
  have h : (quotientToTensor K L).toRingHom.comp (toQuotient K L) =
      (Algebra.TensorProduct.includeRight : K[X][Y] →ₐ[Polynomial K] LeftTensor K L).toRingHom := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        change quotientToTensor K L (toQuotient K L (C (C a))) = _
        rw [toQuotient_constant, AlgHom.commutes]
        change algebraMap (Polynomial K) L (C a) ⊗ₜ[Polynomial K] (1 : K[X][Y]) =
          1 ⊗ₜ[Polynomial K] C (C a)
        have hh := Algebra.TensorProduct.tmul_one_eq_one_tmul (R := Polynomial K)
          (A := L) (B := K[X][Y]) (C a)
        have hp : algebraMap (Polynomial K) K[X][Y] (C a) = C (C a) :=
          (NodeSmoothing.parameterMap K).commutes a
        rw [hp] at hh
        exact hh
      · change quotientToTensor K L (toQuotient K L (innerX K)) = _
        rw [toQuotient_inner, quotientToTensor_mk, planeToTensor_inner]
        rfl
    · change quotientToTensor K L (toQuotient K L (outerY K)) = _
      rw [toQuotient_outer, quotientToTensor_mk, planeToTensor_outer]
      rfl
  exact RingHom.congr_fun h f

theorem backward_forward (t : LeftTensor K L) :
    quotientToTensor K L (tensorToQuotient K L t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul a f =>
    rw [tensorToQuotient_tmul, map_mul, AlgHom.commutes, backward_forward_right]
    change (a ⊗ₜ[Polynomial K] (1 : K[X][Y])) * (1 ⊗ₜ[Polynomial K] f) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem forward_backward (t : QuotientRing K L) :
    tensorToQuotient K L (quotientToTensor K L t) = t := by
  have h : (tensorToQuotient K L).comp (planeToTensor K L) =
      Ideal.Quotient.mkₐ L (Hyperbola.equationIdeal L (value K L)) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro a
        change tensorToQuotient K L (planeToTensor K L (algebraMap L L[X][Y] a)) = _
        rw [AlgHom.commutes, AlgHom.commutes]
        rfl
      · change tensorToQuotient K L (planeToTensor K L (innerX L)) = _
        rw [planeToTensor_inner, tensorToQuotient_tmul, map_one, one_mul, toQuotient_inner]
        rfl
    · change tensorToQuotient K L (planeToTensor K L (outerY L)) = _
      rw [planeToTensor_outer, tensorToQuotient_tmul, map_one, one_mul, toQuotient_outer]
      rfl
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [quotientToTensor_mk]
  exact AlgHom.congr_fun h p

def leftTensorEquiv : LeftTensor K L ≃ₐ[L] QuotientRing K L where
  __ := tensorToQuotient K L
  invFun := quotientToTensor K L
  left_inv := backward_forward K L
  right_inv := forward_backward K L

/-- The right L scalar is transported by the genuine tensor commutation map. -/
def rightToLeft :
    letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
    K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] LeftTensor K L := by
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact { (Algebra.TensorProduct.comm (Polynomial K) K[X][Y] L).toRingEquiv with
    commutes' := fun _ => rfl }

def rightTensorEquiv :
    letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
    K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] QuotientRing K L := by
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact (rightToLeft K L).trans (leftTensorEquiv K L)

@[simp] theorem rightTensorEquiv_tmul (f : K[X][Y]) (a : L) :
    rightTensorEquiv K L (f ⊗ₜ[Polynomial K] a) =
      algebraMap L (QuotientRing K L) a * toQuotient K L f := by
  change tensorToQuotient K L (a ⊗ₜ[Polynomial K] f) = _
  exact tensorToQuotient_tmul K L a f

end Algebra
end WP.Geometry.GeneralNodeTensor

namespace WP.Geometry.GeneralFieldFibre
open Polynomial Algebra TensorProduct NodeAlgebra
open scoped TensorProduct Polynomial.Bivariate
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

abbrev AffineQuotient := Hyperbola.CoordinateRing L (scalarValue K L ρ)
def affineQuotientMap : K[X][Y] →+* AffineQuotient K L ρ :=
  (Ideal.Quotient.mk (Hyperbola.equationIdeal L (scalarValue K L ρ))).comp
    (coefficientPlaneMap K L ρ)

/-- The original T↦XY tensor with the point rho, using its actual right L action. -/
def tensorEquiv :
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  K[X][Y] ⊗[Polynomial K] L ≃ₐ[L] AffineQuotient K L ρ := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact GeneralNodeTensor.rightTensorEquiv K L

theorem tensorEquiv_tmul (f : K[X][Y]) (a : L) :
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  tensorEquiv K L ρ (f ⊗ₜ[Polynomial K] a) =
    algebraMap L (AffineQuotient K L ρ) a * affineQuotientMap K L ρ f := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  exact GeneralNodeTensor.rightTensorEquiv_tmul K L f a

theorem tensorEquiv_comp_left :
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  (tensorEquiv K L ρ).toRingHom.comp
    (Algebra.TensorProduct.includeLeftRingHom : K[X][Y] →+* K[X][Y] ⊗[Polynomial K] L) =
      affineQuotientMap K L ρ := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  apply RingHom.ext
  intro f
  change tensorEquiv K L ρ (f ⊗ₜ[Polynomial K] (1 : L)) = _
  rw [tensorEquiv_tmul, map_one, one_mul]

theorem tensorEquiv_comp_right :
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  (tensorEquiv K L ρ).toRingHom.comp
    (Algebra.TensorProduct.includeRight : L →ₐ[Polynomial K] K[X][Y] ⊗[Polynomial K] L).toRingHom =
      algebraMap L (AffineQuotient K L ρ) := by
  letI : Algebra (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterAlgebra K
  letI : Module (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterModule K
  letI : SMul (Polynomial K) K[X][Y] := GeneralNodeTensor.parameterSMul K
  letI : Algebra (Polynomial K) L := pointAlgebra K L ρ
  letI : Module (Polynomial K) L := (pointAlgebra K L ρ).toModule
  letI : SMul (Polynomial K) L := (pointAlgebra K L ρ).toSMul
  letI : Algebra L (K[X][Y] ⊗[Polynomial K] L) := Algebra.TensorProduct.rightAlgebra
  apply RingHom.ext
  intro a
  change tensorEquiv K L ρ ((1 : K[X][Y]) ⊗ₜ[Polynomial K] a) = _
  rw [tensorEquiv_tmul, map_one, mul_one]

@[simp] theorem affineQuotientMap_inner : affineQuotientMap K L ρ (innerX K) =
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (scalarValue K L ρ)) (innerX L) := by
  rw [affineQuotientMap, RingHom.comp_apply, coefficientPlaneMap_inner]
@[simp] theorem affineQuotientMap_outer : affineQuotientMap K L ρ (outerY K) =
    Ideal.Quotient.mk (Hyperbola.equationIdeal L (scalarValue K L ρ)) (outerY L) := by
  rw [affineQuotientMap, RingHom.comp_apply, coefficientPlaneMap_outer]
@[simp] theorem affineQuotientMap_constant (a : K) : affineQuotientMap K L ρ (C (C a)) =
    algebraMap L (AffineQuotient K L ρ) (groundMap K L ρ a) := by
  rw [affineQuotientMap, RingHom.comp_apply, coefficientPlaneMap_constant]
  rfl

end WP.Geometry.GeneralFieldFibre
