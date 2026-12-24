import Papers.WP.Proof.AlgebraicGeometry.ActualPencilBasisTransport

/-! The graded algebra from the table commutes with arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    {S : Type} [CommRing S] [Algebra ℂ S]
    {p : Coord (weight m r) none →ₐ[ℂ] R}
    {q : Coord (weight m r) none →ₐ[ℂ] S}
    [Algebra R S] (hf : ∀ i, algebraMap R S (p i) = q i)

attribute [local instance] standardGrading
namespace Transport

open scoped TensorProduct
local notation "f" => algebraMap R S

def tensor : S ⊗[R] Fibre p →ₐ[S] Fibre q := by
  let _ : Algebra R (Fibre q) := Algebra.compHom (Fibre q) f
  let _ : IsScalarTower R S (Fibre q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : Fibre p →ₐ[R] Fibre q := {
    toRingHom := change f hf
    commutes' := change_ground f hf }
  exact Algebra.TensorProduct.lift (Algebra.ofId S (Fibre q)) u (fun _ _ => Commute.all _ _)

theorem tensor_apply (x : Fibre p) :
    tensor hf (1 ⊗ₜ[R] x) = change f hf x := by
  let _ : Algebra R (Fibre q) := Algebra.compHom (Fibre q) f
  let _ : IsScalarTower R S (Fibre q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold tensor
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

theorem tensor_bijective : Function.Bijective (tensor hf) := by
  let b := (fullBasis p).baseChange S
  let e := b.equiv (fullBasis q) (Equiv.refl _)
  have h : (tensor hf).toLinearMap = e.toLinearMap := by
    apply b.ext
    intro z
    rw [AlgHom.toLinearMap_apply, LinearEquiv.coe_coe]
    change tensor hf (b z) = (b.equiv (fullBasis q) (Equiv.refl _)) (b z)
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    unfold b
    rw [Module.Basis.baseChange_apply, tensor_apply, change_basis]
  change Function.Bijective (tensor hf).toLinearMap
  rw [h]
  exact e.bijective

def equiv : S ⊗[R] Fibre p ≃ₐ[S] Fibre q := AlgEquiv.ofBijective _ (tensor_bijective hf)

theorem equiv_apply (x : Fibre p) :
    equiv hf (1 ⊗ₜ[R] x) = change f hf x := tensor_apply hf x

end Transport


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
