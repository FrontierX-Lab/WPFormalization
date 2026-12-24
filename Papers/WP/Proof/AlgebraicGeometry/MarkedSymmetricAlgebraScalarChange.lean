import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! The scalar change of a symmetric algebra through its degree-one generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]

local instance : Algebra R (SymmetricAlgebra S N) := ((algebraMap S (SymmetricAlgebra S N)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (SymmetricAlgebra S N) := IsScalarTower.of_algebraMap_eq' rfl

variable (e : S ⊗[R] M ≃ₗ[S] N)

private def symmetricToExtended : S ⊗[R] SymmetricAlgebra R M →ₐ[S] SymmetricAlgebra S N :=
  AlgHom.liftEquiv R S (SymmetricAlgebra R M) (SymmetricAlgebra S N) (SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι S N ∘ₗ e.toLinearMap).restrictScalars R ∘ₗ TensorProduct.mk R S M 1))

private def extendedToSymmetric : SymmetricAlgebra S N →ₐ[S] S ⊗[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.lift (
    ((Algebra.TensorProduct.includeRight (R := R) (A := S)).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R M).liftBaseChange S ∘ₗ e.symm.toLinearMap)

private theorem symmetricToExtended_tmul_ι (s : S) (x : M) :
    symmetricToExtended e (s ⊗ₜ[R] SymmetricAlgebra.ι R M x) = SymmetricAlgebra.ι S N (e (s ⊗ₜ[R] x)) := by
  rw [symmetricToExtended, AlgHom.liftEquiv_tmul, SymmetricAlgebra.lift_ι_apply]
  change s • SymmetricAlgebra.ι S N (e (1 ⊗ₜ[R] x)) = _
  rw [← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem extendedToSymmetric_ι_tmul (s : S) (x : M) :
    extendedToSymmetric e (SymmetricAlgebra.ι S N (e (s ⊗ₜ[R] x))) =
      s ⊗ₜ[R] SymmetricAlgebra.ι R M x := by
  rw [extendedToSymmetric, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.liftBaseChange_tmul]
  change s • ((1 : S) ⊗ₜ[R] SymmetricAlgebra.ι R M x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem extendedToSymmetric_left_inv :
    (extendedToSymmetric e).comp (symmetricToExtended e) = AlgHom.id S (S ⊗[R] SymmetricAlgebra R M) := by
  apply Algebra.TensorProduct.ext_ring
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change extendedToSymmetric e (symmetricToExtended e ((1 : S) ⊗ₜ[R] SymmetricAlgebra.ι R M x)) = _
  rw [symmetricToExtended_tmul_ι, extendedToSymmetric_ι_tmul]
  rfl

private theorem extendedToSymmetric_right_inv :
    (symmetricToExtended e).comp (extendedToSymmetric e) = AlgHom.id S (SymmetricAlgebra S N) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro n
  obtain ⟨z, rfl⟩ := e.surjective n
  change symmetricToExtended e (extendedToSymmetric e (SymmetricAlgebra.ι S N (e z))) =
    SymmetricAlgebra.ι S N (e z)
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [extendedToSymmetric_ι_tmul, symmetricToExtended_tmul_ι]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The canonical scalar change isomorphism when the changed generator module is given explicitly. -/
def symmetricAlgebraScalarChange : S ⊗[R] SymmetricAlgebra R M ≃ₐ[S] SymmetricAlgebra S N :=
  AlgEquiv.ofAlgHom (symmetricToExtended e) (extendedToSymmetric e)
    (extendedToSymmetric_right_inv e) (extendedToSymmetric_left_inv e)

/-- The scalar extension preserves the designated degree-one generators. -/
theorem symmetricAlgebraScalarChange_tmul_ι (s : S) (x : M) :
    symmetricAlgebraScalarChange e (s ⊗ₜ[R] SymmetricAlgebra.ι R M x) = SymmetricAlgebra.ι S N (e (s ⊗ₜ[R] x)) :=
  symmetricToExtended_tmul_ι e s x

end WP.AlgebraicGeometry
