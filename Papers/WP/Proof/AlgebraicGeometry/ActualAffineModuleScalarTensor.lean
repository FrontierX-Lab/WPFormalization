import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-! The actual two ordinary scalar extensions around a tensor-pushout
coefficient square agree, including their values on simple tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A K B W : Type}
  [CommRing R] [CommRing A] [CommRing K] [CommRing B]
  [Algebra R A] [Algebra R K] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
  (e : (A ⊗[R] K) ≃ₐ[A] B)

/-- A pushout chart's tensor extension through the actual coefficient ring
is the original ground extension of its module. -/
def actualAffineModuleScalarTensorEquiv : (K ⊗[R] W) ≃ₗ[R] (B ⊗[A] W) :=
  (TensorProduct.comm R K W).trans <|
    ((AlgebraTensorModule.cancelBaseChange R A A W K).symm.restrictScalars R).trans <|
      ((TensorProduct.comm A W (A ⊗[R] K)).restrictScalars R).trans <|
        (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A W)).restrictScalars R

@[simp] theorem actualAffineModuleScalarTensorEquiv_tmul (a : K) (w : W) :
    actualAffineModuleScalarTensorEquiv e (a ⊗ₜ[R] w) = e (1 ⊗ₜ[R] a) ⊗ₜ[A] w := rfl

end WP.AlgebraicGeometry.MarkedCurves
