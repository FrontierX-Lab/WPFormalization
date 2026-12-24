import Mathlib.RingTheory.Etale.Kaehler

/-! Actual iterated affine restrictions carry the same relative
differential over the original ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R A T U : Type} [CommRing R] [CommRing A] [CommRing T] [CommRing U]
  [Algebra R A] [Algebra R T] [Algebra R U] [Algebra A T] [Algebra A U] [Algebra T U]
  [IsScalarTower R A T] [IsScalarTower R A U] [IsScalarTower R T U] [IsScalarTower A T U]

/-- Two successive genuine affine maps give the same relative
Kähler map as their composite over the original base. -/
theorem actualRelativeDifferentialMap_comp :
    ((KaehlerDifferential.map R R T U).restrictScalars A).comp (KaehlerDifferential.map R R A T) =
      KaehlerDifferential.map R R A U := by
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  change KaehlerDifferential.map R R T U
      (KaehlerDifferential.map R R A T (KaehlerDifferential.D R A a)) =
    KaehlerDifferential.map R R A U (KaehlerDifferential.D R A a)
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply A T U]

variable [Algebra.FormallyEtale A T] [Algebra.FormallyEtale T U] [Algebra.FormallyEtale A U]

/-- The original étale coefficient extension is associative on the
literal relative differentials and their actual tensor modules. -/
theorem actualRelativeDifferentialEtaleTensor_comp :
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A U).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U Ω[A⁄R]).toLinearMap =
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R T U).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lTensor U U
          (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T).toLinearMap) := by
  let f := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A U).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U Ω[A⁄R]).toLinearMap
  let g := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R T U).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor U U (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T).toLinearMap)
  change f = g
  apply TensorProduct.AlgebraTensorModule.ext
  intro u z
  have h (u : U) :
      (f.restrictScalars T).comp (TensorProduct.mk T U (T ⊗[A] Ω[A⁄R]) u) =
        (g.restrictScalars T).comp (TensorProduct.mk T U (T ⊗[A] Ω[A⁄R]) u) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t x
    change f (u ⊗ₜ[T] (t ⊗ₜ[A] x)) = g (u ⊗ₜ[T] (t ⊗ₜ[A] x))
    simp only [f, g, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, map_smul]
    have hm : KaehlerDifferential.map R R T U (KaehlerDifferential.map R R A T x) =
        KaehlerDifferential.map R R A U x :=
      DFunLike.congr_fun (actualRelativeDifferentialMap_comp (R := R) (A := A) (T := T) (U := U)) x
    rw [hm, ← IsScalarTower.algebraMap_smul U t, smul_eq_mul]
    rw [← IsScalarTower.algebraMap_smul U t, smul_smul, mul_comm u]
  exact DFunLike.congr_fun (h u) z

end WP.AlgebraicGeometry
