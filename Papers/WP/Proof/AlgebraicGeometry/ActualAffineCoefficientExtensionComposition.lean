import Papers.WP.Proof.AlgebraicGeometry.AffineLineCoactionEffectiveDescent

/-! The module-category scalar extensions along the actual affine maps
are the literal tensor modules, compatibly with their composition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1200
set_option maxHeartbeats 1100000

open CategoryTheory TensorProduct
open scoped TensorProduct ChangeOfRings

namespace WP.AlgebraicGeometry

variable {A T U : Type} [CommRing A] [CommRing T] [CommRing U]
  [Algebra A T] [Algebra T U] [Algebra A U] [IsScalarTower A T U]

private abbrev carrier (a : Algebra A T) (M : ModuleCat A) : ModuleCat T :=
  let _ := a
  ModuleCat.of T (T ⊗[A] M)

omit [Algebra A T] in
private theorem coefficient_cast_tmul (f : A →+* T) (a : Algebra A T)
    (h : f.toAlgebra = a) (M : ModuleCat A) (t : T) (m : M) :
    (eqToIso (congrArg (fun z => carrier z M) h)).hom (t ⊗ₜ[A,f] m) =
      (let _ := a; t ⊗ₜ[A] m) := by
  subst a
  rfl

/-- Scalar extension along the given actual map has the indicated tensor
presentation for its exact algebra structure. -/
def affineCoefficientTensorIso (f : A →+* T) (h : f = algebraMap A T) (M : ModuleCat A) :
    (ModuleCat.extendScalars f).obj M ≅ ModuleCat.of T (T ⊗[A] M) :=
  eqToIso (congrArg (fun z => carrier z M) (h ▸ toAlgebra_algebraMap))

/-- The comparison preserves each literal elementary tensor. -/
@[simp] theorem affineCoefficientTensorIso_hom_tmul (f : A →+* T) (h : f = algebraMap A T)
    (M : ModuleCat A) (t : T) (m : M) :
    (affineCoefficientTensorIso f h M).hom (t ⊗ₜ[A,f] m) = t ⊗ₜ[A] m :=
  coefficient_cast_tmul f _ (h ▸ toAlgebra_algebraMap) M t m

/-- The actual scalar-extension comparison transports each linear map
to its tensor extension on the literal coefficient module. -/
theorem affineCoefficientTensorIso_naturality (f : A →+* T) (h : f = algebraMap A T)
    {M N : ModuleCat A} (e : M ⟶ N) :
    (ModuleCat.extendScalars f).map e ≫ (affineCoefficientTensorIso f h N).hom =
      (affineCoefficientTensorIso f h M).hom ≫
        ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lTensor T T e.hom) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (affineCoefficientTensorIso f h N).hom ((ModuleCat.extendScalars f).map e ((1 : T) ⊗ₜ[A,f] x)) =
    (TensorProduct.AlgebraTensorModule.lTensor T T e.hom)
      ((affineCoefficientTensorIso f h M).hom ((1 : T) ⊗ₜ[A,f] x))
  let l := TensorProduct.AlgebraTensorModule.lTensor T T e.hom
  calc
    _ = (affineCoefficientTensorIso f h N).hom ((1 : T) ⊗ₜ[A,f] e x) :=
      congrArg (fun y => (affineCoefficientTensorIso f h N).hom y)
        (ModuleCat.ExtendScalars.map_tmul f e 1 x)
    _ = (1 : T) ⊗ₜ[A] e x := affineCoefficientTensorIso_hom_tmul f h N 1 (e x)
    _= l ((1 : T) ⊗ₜ[A] x) := rfl
    _ = _ := (congrArg (fun y => l y) (affineCoefficientTensorIso_hom_tmul f h M 1 x)).symm

/-- The composite category comparison agrees with the actual multiplication
and cancellation map on the same iterated tensor module. -/
theorem affineCoefficientTensorIso_comp (M : ModuleCat A) :
    (ModuleCat.extendScalarsComp (algebraMap A T) (algebraMap T U)).app M ≪≫
      (ModuleCat.extendScalars (algebraMap T U)).mapIso
        (affineCoefficientTensorIso (algebraMap A T) rfl M) ≪≫
      affineCoefficientTensorIso (algebraMap T U) rfl (ModuleCat.of T (T ⊗[A] M)) ≪≫
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U M).toModuleIso =
    affineCoefficientTensorIso ((algebraMap T U).comp (algebraMap A T))
      (IsScalarTower.algebraMap_eq A T U).symm M := by
  apply Iso.ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let f := algebraMap A T
  let g := algebraMap T U
  let c := TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U M
  let e := affineCoefficientTensorIso f rfl M
  let e' := affineCoefficientTensorIso g rfl (ModuleCat.of T (T ⊗[A] M))
  let d := affineCoefficientTensorIso (g.comp f) (IsScalarTower.algebraMap_eq A T U).symm M
  change c (e'.hom ((ModuleCat.extendScalars g).map e.hom
    (((ModuleCat.extendScalarsComp f g).app M).hom ((1 : U) ⊗ₜ[A,g.comp f] x)))) =
    d.hom ((1 : U) ⊗ₜ[A,g.comp f] x)
  calc
    _ = c (e'.hom ((ModuleCat.extendScalars g).map e.hom ((1 : U) ⊗ₜ[T,g] ((1 : T) ⊗ₜ[A,f] x)))) :=
      congrArg (fun y => c (e'.hom ((ModuleCat.extendScalars g).map e.hom y)))
        (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M x)
    _ = c (e'.hom ((1 : U) ⊗ₜ[T,g] e.hom ((1 : T) ⊗ₜ[A,f] x))) :=
      congrArg (fun y => c (e'.hom y))
        (ModuleCat.ExtendScalars.map_tmul g e.hom 1 ((1 : T) ⊗ₜ[A,f] x))
    _ = c (e'.hom ((1 : U) ⊗ₜ[T,g] ((1 : T) ⊗ₜ[A] x))) :=
      congrArg (fun y => c (e'.hom ((1 : U) ⊗ₜ[T,g] y)))
        (affineCoefficientTensorIso_hom_tmul f rfl M 1 x)
    _ = c ((1 : U) ⊗ₜ[T] ((1 : T) ⊗ₜ[A] x)) :=
      congrArg c (affineCoefficientTensorIso_hom_tmul g rfl (ModuleCat.of T (T ⊗[A] M)) 1
        ((1 : T) ⊗ₜ[A] x))
    _ = (1 : U) ⊗ₜ[A] x := by simp [c]
    _ = _ := (affineCoefficientTensorIso_hom_tmul (g.comp f) _ M 1 x).symm

end WP.AlgebraicGeometry
