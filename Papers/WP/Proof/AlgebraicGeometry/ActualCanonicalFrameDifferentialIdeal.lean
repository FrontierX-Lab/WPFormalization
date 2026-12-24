import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFrameDifferentialIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits

/-! Differential ideals of the true relative canonical frames on the original affine scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (L : ActualRelativeAffineCanonicalLine R A) (e : A ≃ₗ[A] L.coefficientModule)

/-- The fundamental differential measured in a specified generator of the canonical line. -/
def actualCanonicalFrameDerivative : Derivation R A A :=
  (e.symm.toLinearMap.comp L.fundamental).compDer (D R A)

theorem actualCanonicalFrameDerivative_apply (a : A) :
    actualCanonicalFrameDerivative L e a = e.symm (L.fundamental (D R A a)) := rfl

variable (T : Type) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
    [Algebra.Etale A T]

/-- The ordinary coefficient in the canonical frame is carried to its actual
restriction in the tensor frame under an étale map. -/
theorem actualCanonicalFrameDerivative_etale (a : A) :
    extensionFrame (T := T) e (algebraMap A T (actualCanonicalFrameDerivative L e a)) =
      L.extensionFundamental (T := T) (D R T (algebraMap A T a)) := by
  have he (x : A) : algebraMap A T x ⊗ₜ[A] e 1 = (1 : T) ⊗ₜ[A] e x := by
    have h := TensorProduct.smul_tmul (R := A) x (1 : T) (e 1)
    simpa only [← map_smul, smul_eq_mul, Algebra.smul_def, mul_one] using h
  rw [extensionFrame_apply, he, actualCanonicalFrameDerivative_apply,
    LinearEquiv.apply_symm_apply]
  change _ = (AlgebraTensorModule.lTensor T T L.fundamental)
    ((tensorKaehlerEquivOfFormallyEtale R A T).symm (D R T (algebraMap A T a)))
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]

private theorem smooth_ideal (f : Ω[A⁄R] ≃ₗ[A] A) :
    actualDifferentialIdeal (f.compDer (D R A)) = ⊤ := by
  apply top_unique
  have h := congrArg (Submodule.map f.toLinearMap) (span_range_derivation R A)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr f.surjective] at h
  exact h.ge

theorem actualCanonicalFrameDerivative_ideal_smooth
    (hs : Smooth (Spec.algebraMap R A)) :
    actualDifferentialIdeal (actualCanonicalFrameDerivative L e) = ⊤ := by
  let : Algebra.Smooth R A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  cases L with
  | smooth _ => exact smooth_ideal e.symm
  | @nodal C B _ _ _ _ _ _ _ c =>
    exact smooth_ideal (actualEtaleNodeAdjunctionFundamental_smoothIso (A := A) c ≪≫ₗ e.symm)

set_option maxRecDepth 2900 in
set_option maxHeartbeats 1850000 in
-- Change from the extended given frame to the native adjunction generator and descend.
/-- The canonical differential ideal is generated modulo its square by its
own derivatives, for every genuine affine smooth or nodal presentation. -/
theorem actualCanonicalFrameDerivative_ideal :
    let δ := actualCanonicalFrameDerivative L e
    let I := actualDifferentialIdeal δ
    I ≤ Ideal.span (δ '' (I : Set A)) ⊔ I * I := by
  cases L with
  | smooth hs =>
    intro δ I
    have h : I = ⊤ := smooth_ideal e.symm
    rw [h,Ideal.top_mul, sup_top_eq]
  | @nodal C B _ _ _ _ _ _ _ c =>
    let L : ActualRelativeAffineCanonicalLine R A := .nodal C B c
    let E := actualAffineNodalCanonicalNativeFrame (A := A) c
    let H := extensionFrame (T := B) e ≪≫ₗ E
    let u := linearFrameCoefficient H
    apply actualDifferentialIdeal_descend (actualCanonicalFrameDerivative L e)
      (actualNodalFrameDerivative c) (u : B) u.isUnit _ (actualAffineNodeDifferentialFrame_ideal c)
    intro a
    change actualAffineNodeDifferentialFrame c (D R B (algebraMap A B a)) =
      H 1 * algebraMap A B (actualCanonicalFrameDerivative L e a)
    rw [← actualAffineNodalCanonicalNativeFrame_fundamental (A := A) c]
    have h := H.map_smul (algebraMap A B (actualCanonicalFrameDerivative L e a)) (1 : B)
    rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h
    rw [← h]
    exact congrArg E (actualCanonicalFrameDerivative_etale L e B a).symm

end WP.AlgebraicGeometry.MarkedCurves
