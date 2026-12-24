import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenModuleTensor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! An original quasi-coherent section on an affine open surjects onto
the genuine pullback along any closed subscheme of that open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1250000 in
-- The actual affine pullback identifies the evaluation map with the tensor unit.
/-- The adjoint evaluation on the true inverse image of an affine open
is surjective for a closed immersion and an original quasi-coherent module. -/
theorem actualAffineClosedImmersion_moduleSection_surjective
    {X Y : Scheme.{0}} (f : Y ⟶ X) [IsClosedImmersion f] {U : X.Opens} (hU : IsAffineOpen U)
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (e : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso e] :
    Function.Surjective (fun s : Γ(M, U) =>
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e).app U s) := by
  let V := f ⁻¹ᵁ U
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let _ : Algebra A B := (f.app U).hom.toAlgebra
  let T := actualAffineOpenModuleTensorEquiv f hU (hU.preimage f) M N e
  have hUnit : Function.Surjective (fun s : Γ(M, U) => (1 : B) ⊗ₜ[A] s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul b x =>
      obtain ⟨a, ha⟩ := f.app_surjective U hU b
      have h : a • (1 : B) = b := by
        change f.app U a * 1 = b
        rw [mul_one, ha]
      exact ⟨a • x, (TensorProduct.tmul_smul a 1 x).trans (congrArg (fun b => b ⊗ₜ[A] x) h)⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      change (1 : B) ⊗ₜ[A] a = x at ha
      change (1 : B) ⊗ₜ[A] b = y at hb
      change (1 : B) ⊗ₜ[A] (a + b) = x + y
      rw [TensorProduct.tmul_add, ha, hb]
  intro t
  obtain ⟨s, hs⟩ := hUnit (T.symm t)
  refine ⟨s, ?_⟩
  change ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N e).app U s = t
  exact (actualAffineOpenModuleTensorEquiv_one_tmul f hU (hU.preimage f) M N e s).symm.trans
    ((congrArg T hs).trans (T.apply_symm_apply t))

end WP.AlgebraicGeometry.MarkedCurves
