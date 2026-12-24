import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! Normalized pole differentials and their actual scalar extensions. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R M N V : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module R M] [Module R N] [Module R V] (S : Type) [CommRing S] [Algebra R S]

/-- Evaluation of the scalar-extended regular term in the new ground ring. -/
def actualCochainScalarEvaluation (e : M →ₗ[R] R) : S ⊗[R] M →ₗ[S] S :=
  (AlgebraTensorModule.rid R S S).toLinearMap.comp (e.baseChange S)

private abbrev scalarValuePair : S ⊗[R] (N × R) ≃ₗ[S] (S ⊗[R] N) × S :=
  TensorProduct.prodRight R S S N R ≪≫ₗ
    (LinearEquiv.refl S (S ⊗[R] N)).prodCongr (AlgebraTensorModule.rid R S S)

/-- A regular cochain and its evaluation are transported in the same tensor square. -/
theorem actualCochainScalarEvaluation_injective_iff (d : M →ₗ[R] N) (e : M →ₗ[R] R) :
    Function.Injective ((d.prod e).lTensor S) ↔
      Function.Injective ((d.baseChange S).prod (actualCochainScalarEvaluation S e)) := by
  let f := (d.baseChange S).prod (actualCochainScalarEvaluation S e)
  let a := scalarValuePair (R := R) (N := N) S
  have square (x : S ⊗[R] M) : a ((d.prod e).lTensor S x) = f x := by
    induction x using TensorProduct.inductionOn with
    | tmul => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro h x y hxy
    apply h
    apply a.injective
    rw [square, square]
    exact hxy
  · intro h x y hxy
    apply h
    exact (square x).symm.trans ((congrArg a hxy).trans (square y))

/-- The same formula with all chosen pole directions. No tensor exactness assumption
is used to identify these two differentials. -/
theorem actualNormalizedPoleTensor_injective_iff (d : M →ₗ[R] N) (c : V →ₗ[R] N)
    (e : M →ₗ[R] R) :
    Function.Injective (((d.prod e).coprod (c.prod (0 : V →ₗ[R] R))).lTensor S) ↔
      Function.Injective (((d.baseChange S).prod (actualCochainScalarEvaluation S e)).coprod
        ((c.baseChange S).prod (0 : S ⊗[R] V →ₗ[S] S))) := by
  let a := TensorProduct.prodRight R S S M V
  let b := scalarValuePair (R := R) (N := N) S
  let f := (d.prod e).coprod (c.prod (0 : V →ₗ[R] R))
  let g := ((d.baseChange S).prod (actualCochainScalarEvaluation S e)).coprod
    ((c.baseChange S).prod (0 : S ⊗[R] V →ₗ[S] S))
  have square (x : S ⊗[R] (M × V)) : b (f.lTensor S x) = g (a x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s x =>
      change (s ⊗ₜ[R] (d x.1 + c x.2), (e x.1 + 0) • s) =
        (s ⊗ₜ[R] d x.1 + s ⊗ₜ[R] c x.2, e x.1 • s + 0)
      rw [tmul_add, add_zero, add_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro h x y hxy
    apply a.symm.injective
    apply h
    apply b.injective
    change b (f.lTensor S (a.symm x)) = b (f.lTensor S (a.symm y))
    rw [square, square, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hxy
  · intro h x y hxy
    apply a.injective
    apply h
    exact (square x).symm.trans ((congrArg b hxy).trans (square y))

end WP.AlgebraicGeometry
