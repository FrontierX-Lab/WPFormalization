import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! The canonical maps from affine scalar extension of sections to the actual
sections after base change preserve every original open restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (h : g ≫ q = p ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (M : X.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ⟶ N)

private abbrev sourceSection (U : X.Opens) :=
  ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op U)

private abbrev targetSection (U : X.Opens) :=
  ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op (g ⁻¹ᵁ U))

/-- Extend the actual pullback section map by the genuine target ground scalars. -/
def actualGroundPullbackSectionTensor (U : X.Opens) :
    (K ⊗[R] sourceSection q M U) →ₗ[K] targetSection p g N U := by
  let S := sourceSection q M U
  let T := targetSection p g N U
  letI : Module R T := Module.compHom T (algebraMap R K)
  letI : IsScalarTower R K T := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : S →ₗ[R] T :=
    { toFun := actualGroundPullbackSection q p g h M N e U
      map_add' := map_add _
      map_smul' := fun r s => (actualGroundPullbackSection q p g h M N e U).map_smulₛₗ r s }
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a => a • f
      map_add' := fun a b => add_smul a b f
      map_smul' := fun a b => smul_assoc a b f }

@[simp] theorem actualGroundPullbackSectionTensor_tmul (U : X.Opens) (a : K)
    (s : sourceSection q M U) :
    actualGroundPullbackSectionTensor q p g h M N e U (a ⊗ₜ[R] s) =
      a • actualGroundPullbackSection q p g h M N e U s := rfl

/-- Tensor extension intertwines the literal restriction on the pulled-back sections. -/
theorem actualGroundPullbackSectionTensor_restrict {U V : X.Opens} (i : V ≤ U)
    (w : K ⊗[R] sourceSection q M U) :
    actualGroundPullbackSectionTensor q p g h M N e V
        (TensorProduct.AlgebraTensorModule.lTensor K K
          (((affineGroundModuleSheafFunctor q).obj M).obj.map (homOfLE i).op).hom w) =
      (((affineGroundModuleSheafFunctor p).obj N).obj.map
        ((Opens.map g.base).map (homOfLE i)).op).hom
          (actualGroundPullbackSectionTensor q p g h M N e U w) := by
  induction w using TensorProduct.inductionOn with
  | tmul a s =>
      rw [TensorProduct.AlgebraTensorModule.lTensor_tmul, actualGroundPullbackSectionTensor_tmul,
        actualGroundPullbackSectionTensor_tmul, map_smul]
      congr 1
      exact actualGroundPullbackSection_restrict q p g h M N e i s
  | add x y hx hy => simp only [map_add, hx, hy]

end WP.AlgebraicGeometry.MarkedCurves
