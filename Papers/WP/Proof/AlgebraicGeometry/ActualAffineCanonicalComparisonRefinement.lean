import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits

/-! Genuine affine pullback of the actual canonical comparison agrees
with the direct comparison on the further affine coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A B T U : Type} [Field K] [CommRing A] [CommRing B] [CommRing T] [CommRing U]
  [Algebra K A] [Algebra K B] [Algebra K T] [Algebra K U]
  [Algebra A T] [Algebra B T] [Algebra A U] [Algebra B U] [Algebra T U]
  [IsScalarTower K A T] [IsScalarTower K B T] [IsScalarTower K A U] [IsScalarTower K B U]
  [IsScalarTower K T U] [IsScalarTower A T U] [IsScalarTower B T U]
  [Algebra.Etale A T] [Algebra.Etale B T] [Algebra.Etale A U] [Algebra.Etale B U]
  [Algebra.Etale T U]

/-- The literal affine refinement of an associated coefficient tensor
reads in the direct tensor over the original coefficient ring. -/
def actualAffineTensorRefinementIso {D : Type} [CommRing D] [Algebra D T] [Algebra D U]
    [IsScalarTower D T U] (L : ModuleCat.{0} D) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap T U)))).obj
      (tilde (R := CommRingCat.of T) (ModuleCat.of T (T ⊗[D] L))) ≅
    tilde (R := CommRingCat.of U) (ModuleCat.of U (U ⊗[D] L)) :=
  affineTensorPullback (CommRingCat.ofHom (algebraMap T U)) rfl (ModuleCat.of T (T ⊗[D] L)) ≪≫
    (tilde.functor (CommRingCat.of U)).mapIso
      (AlgebraTensorModule.cancelBaseChange D T U U L).toModuleIso

set_option maxRecDepth 2200 in
set_option maxHeartbeats 2450000 in
-- Compare the original two coefficient tensors using their literal cancellation maps.
/-- The genuine affine inverse image of the original coefficient
comparison becomes the direct comparison under its exact affine
tensor refinement isomorphisms. -/
theorem actualAffineCanonicalComparison_refine
    (L : ActualRelativeAffineCanonicalLine K A) (M : ActualRelativeAffineCanonicalLine K B)
    (e : B ≃ₗ[B] M.coefficientModule) :
    let a := CommRingCat.ofHom (algebraMap T U)
    let F := Scheme.Modules.pullback (Spec.map a)
    let β := (L.extensionCompare (T := T) M).val.toModuleIso.hom
    let γ := (L.extensionCompare (T := U) M).val.toModuleIso.hom
    F.map ((tilde.functor (CommRingCat.of T)).map β) ≫
      (actualAffineTensorRefinementIso (T := T) (U := U) M.coefficientModule).hom =
    (actualAffineTensorRefinementIso (T := T) (U := U) L.coefficientModule).hom ≫
      (tilde.functor (CommRingCat.of U)).map γ := by
  let a := CommRingCat.ofHom (algebraMap T U)
  let F := Scheme.Modules.pullback (Spec.map a)
  let G := tilde.functor (CommRingCat.of U)
  let H := tilde.functor (CommRingCat.of T)
  let L₀ := ModuleCat.of T (T ⊗[A] L.coefficientModule)
  let M₀ := ModuleCat.of T (T ⊗[B] M.coefficientModule)
  let β := (L.extensionCompare (T := T) M).val.toModuleIso.hom
  let γ := (L.extensionCompare (T := U) M).val.toModuleIso.hom
  let s := (AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule).toModuleIso.hom
  let t := (AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule).toModuleIso.hom
  let d := ModuleCat.ofHom (AlgebraTensorModule.lTensor U U β.hom)
  have hd : d ≫ t = s ≫ γ := by
    apply ModuleCat.hom_ext
    apply AlgebraTensorModule.ext
    intro u m
    have he := DFunLike.congr_fun
      (L.extensionCompare_cancelBaseChange (T := T) (U := U) M (extensionFrame (T := U) e))
      (u ⊗ₜ[T] m)
    change (AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule ≪≫ₗ
      (L.extensionCompare (T := U) M).val) (u ⊗ₜ[T] m) =
      (AlgebraTensorModule.congr (LinearEquiv.refl U U) (L.extensionCompare (T := T) M).val ≪≫ₗ
        AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule) (u ⊗ₜ[T] m) at he
    change t ((AlgebraTensorModule.lTensor U U β.hom) (u ⊗ₜ[T] m)) = γ (s (u ⊗ₜ[T] m))
    rw [AlgebraTensorModule.lTensor_tmul]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul] at he
    exact he.symm
  change F.map (H.map β) ≫ (affineTensorPullback a rfl M₀).hom ≫ G.map t =
    ((affineTensorPullback a rfl L₀).hom ≫ G.map s) ≫ G.map γ
  rw [← Category.assoc, affineTensorPullback_naturality a rfl β]
  simp only [Category.assoc]
  rw [← G.map_comp, ← G.map_comp, hd]

end WP.AlgebraicGeometry.MarkedCurves
