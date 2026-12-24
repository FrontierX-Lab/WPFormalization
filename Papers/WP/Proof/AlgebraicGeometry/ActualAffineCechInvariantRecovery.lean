import Papers.WP.Proof.AlgebraicGeometry.AffineCoactionInvariantModule
import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineLineUnitCocycle

/-! The recovered line is the literal twisted invariant kernel on its
original affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

private abbrev extension := ModuleCat.extendScalars (algebraMap A B)
private abbrev restriction := ModuleCat.restrictScalars (algebraMap A B)

local instance : ComonadicLeftAdjoint (extension (A := A) (B := B)) :=
  comonadicExtendScalars (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

omit [Module.FaithfullyFlat A B] in
private def ordinaryRestriction (M : Type) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] : (restriction (A := A) (B := B)).obj (ModuleCat.of B M) ≃ₗ[A] M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change (algebraMap A B a) • (show M from x) = a • (show M from x)
    exact IsScalarTower.algebraMap_smul B a (show M from x)

variable (u : (B ⊗[A] B)ˣ)
  (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
  (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
    affineLineCech₁₃ (u : B ⊗[A] B))

/-- The literal module recovered from the normalized affine line unit is
the kernel of the actual two weighted affine pair projections. -/
def recoveredAffineLineOfCechUnit_invariantKernel :
    recoveredAffineLineOfCechUnit u hdiag htriple ≃ₗ[A]
      LinearMap.ker (affineCechInvariantDifference u) := by
  let D := affineLineCoactionOfCechUnit u hdiag htriple
  let G := restriction (A := A) (B := B)
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap A B)
  let C := adj.toComonad
  let J := eqToIso D.property
  let K := (C : ModuleCat B ⥤ ModuleCat B).mapIso J ≪≫
    affineLineCoverPairIso (R := A) (B := B)
  let e : G.obj D.val.A ≃ₗ[A] B := (G.mapIso J).toLinearEquiv ≪≫ₗ ordinaryRestriction B
  let f : G.obj ((C : ModuleCat B ⥤ ModuleCat B).obj D.val.A) ≃ₗ[A] B ⊗[A] B :=
    (G.mapIso K).toLinearEquiv ≪≫ₗ ordinaryRestriction (B ⊗[A] B)
  have hSection (x : G.obj D.val.A) :
      f ((affineCoactionInvariantDifference D.val).hom x) = affineCechInvariantDifference u (e x) := by
    have hInv : J.inv (J.hom x) = x := by
      change (J.hom ≫ J.inv) x = x
      rw [Iso.hom_inv_id]
      rfl
    have hLeft := affineLineCoactionOfCechUnit_apply u hdiag htriple (J.hom x)
    change (affineLineCoverPairIso (R := A) (B := B)).hom
      ((C : ModuleCat B ⥤ ModuleCat B).map J.hom (D.val.a (J.inv (J.hom x)))) =
        J.hom x • (u : B ⊗[A] B) at hLeft
    rw [hInv] at hLeft
    have hNat : (adj.unit.app (G.obj (ModuleCat.of B B))) (J.hom x) =
        (C : ModuleCat B ⥤ ModuleCat B).map J.hom ((adj.unit.app (G.obj D.val.A)) x) :=
      congrArg (fun h => h x) (adj.unit.naturality (G.map J.hom))
    have hRight := affineLineCoverPairIso_adjunctionUnit (R := A) (B := B) (J.hom x)
    change (affineLineCoverPairIso (R := A) (B := B)).hom
      ((adj.unit.app (G.obj (ModuleCat.of B B))) (J.hom x)) = _ at hRight
    rw [hNat] at hRight
    change (affineLineCoverPairIso (R := A) (B := B)).hom
      ((C : ModuleCat B ⥤ ModuleCat B).map J.hom
        ((show (C : ModuleCat B ⥤ ModuleCat B).obj D.val.A from D.val.a x) -
         (show (C : ModuleCat B ⥤ ModuleCat B).obj D.val.A from (adj.unit.app (G.obj D.val.A)) x))) =
      affineCechInvariantDifference u (J.hom x)
    rw [map_sub, map_sub, hLeft, hRight, affineCechInvariantDifference_apply, Algebra.smul_def]
    rfl
  have hKer : (LinearMap.ker (affineCoactionInvariantDifference D.val).hom).map e.toLinearMap =
      LinearMap.ker (affineCechInvariantDifference u) := by
    ext y
    rw [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change affineCechInvariantDifference u (e x) = 0
      rw [← hSection, LinearMap.mem_ker.mp hx, map_zero]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [LinearMap.mem_ker]
      apply f.injective
      rw [hSection, LinearEquiv.apply_symm_apply, hy, map_zero]
  exact recoveredAffineModule_invariantKernel D.val ≪≫ₗ e.ofSubmodules _ _ hKer

/-- The actual recovered affine line commutes with flat scalar extension
and the corresponding true affine pair map. -/
def recoveredAffineLineOfCechUnit_flatBaseChange
    (T : Type) [CommRing T] [Algebra A T] [Module.Flat A T] :
    let uT := Units.map (affineCechPairBaseChange A B T).toMonoidHom u
    ∀ (hdiagT : affineLineCechDiagonal (uT : (T ⊗[A] B) ⊗[T] (T ⊗[A] B)) = 1)
      (htripleT : affineLineCech₁₂ (uT : (T ⊗[A] B) ⊗[T] (T ⊗[A] B)) *
        affineLineCech₂₃ (uT : (T ⊗[A] B) ⊗[T] (T ⊗[A] B)) =
          affineLineCech₁₃ (uT : (T ⊗[A] B) ⊗[T] (T ⊗[A] B))),
      T ⊗[A] recoveredAffineLineOfCechUnit u hdiag htriple ≃ₗ[T]
        recoveredAffineLineOfCechUnit uT hdiagT htripleT := by
  intro uT hdiagT htripleT
  exact TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
      (recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple) ≪≫ₗ
    affineCechInvariantKernel_flatChange T u ≪≫ₗ
    (recoveredAffineLineOfCechUnit_invariantKernel uT hdiagT htripleT).symm

end WP.AlgebraicGeometry
