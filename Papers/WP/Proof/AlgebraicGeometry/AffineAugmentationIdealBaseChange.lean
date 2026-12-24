import Papers.WP.Proof.AlgebraicGeometry.AffineSectionConormalBaseChange
import Mathlib.RingTheory.Flat.Equalizer

/-! The actual augmentation ideal itself commutes with arbitrary affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra R T] (ε : A →ₐ[R] R)

/-- The independently defined ideal of the pulled-back affine section is the
ordinary extension of scalars of the original section ideal. -/
def affineAugmentationIdealBaseChange :
    ((T ⊗[R] A) ⊗[A] (RingHom.ker ε.toRingHom)) ≃ₗ[T ⊗[R] A]
      RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom := by
  letI : Algebra A R := ε.toRingHom.toAlgebra
  letI : IsScalarTower R A R := IsScalarTower.of_algebraMap_eq fun r => by
    change r = ε (algebraMap R A r)
    exact (ε.commutes r).symm
  have hsurj : Function.Surjective (algebraMap A R) :=
    fun r => ⟨algebraMap R A r, ε.commutes r⟩
  let f := Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R A R)
  have hf : RingHom.ker f = RingHom.ker (baseChangedAugmentation (T := T) ε).toRingHom := by
    symm
    change RingHom.ker ((Algebra.TensorProduct.rid R T T).toAlgHom.toRingHom.comp
      f.toRingHom) = RingHom.ker f
    exact RingHom.ker_comp_of_injective _ (Algebra.TensorProduct.rid R T T).injective
  exact (Algebra.kerTensorProductMapIdToAlgHomEquiv R A R T hsurj).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (congrArg
      (fun J : Ideal (T ⊗[R] A) => (J : Submodule (T ⊗[R] A) (T ⊗[R] A))) hf)

/-- On elementary tensors the ideal pullback uses the actual chart
inclusion and the ordinary scalar multiplication on its new ideal. -/
theorem affineAugmentationIdealBaseChange_tmul
    (t : T) (a : A) (i : RingHom.ker ε.toRingHom) :
    (affineAugmentationIdealBaseChange (T := T) ε
      ((t ⊗ₜ[R] a) ⊗ₜ[A] i)).val = t ⊗ₜ[R] (a * i.val) := by
  rfl

end WP.AlgebraicGeometry.MarkedCurves
