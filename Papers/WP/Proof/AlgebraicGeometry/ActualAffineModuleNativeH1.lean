import Papers.WP.Proof.AlgebraicGeometry.ActualSheafCohomologyHomeomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.AffineDerivedH1Vanishing

/-! Transport the proven affine-spectrum H¹ vanishing to any actual
affine scheme with its original native quasi-coherent module. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.AffineH1

set_option maxHeartbeats 1400000 in
-- The quasi-coherent sheaf is the actual restriction along the affine presentation.
/-- Native additive H¹ of a genuine quasi-coherent module on an actual
affine scheme is zero. -/
theorem actualAffineModule_nativeH1_zero {X : Scheme.{0}} [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] :
    letI := structureHasExt X
    Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj M).H 1) := by
  let := structureHasExt X
  let R := Γ(X, ⊤)
  let Y := Spec (CommRingCat.of R)
  let f : Y ≅ X := X.isoSpec.symm
  let E := actualModulePushforwardEquiv f
  let N := M.restrict f.hom
  let c := Scheme.Modules.restrictFunctorIsoPullback f.hom ≪≫
    (Scheme.Modules.pullbackPushforwardAdjunction f.hom).leftAdjointUniq E.symm.toAdjunction
  let w : M ≅ (Scheme.Modules.pushforward f.hom).obj N :=
    (E.counitIso.app M).symm ≪≫ E.functor.mapIso ((c.app M).symm)
  let e := Scheme.forgetToTop.mapIso f
  let := structureHasExt Y
  let N₀ := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
  let N₁ := (TopCat.Sheaf.pushforward AddCommGrpCat e.hom).obj N₀
  have hN₀ : Subsingleton (N₀.H 1) := subsingleton_quasicoherent_H1 N
  let u := nativeSheafCohomology_pushforward_equiv e N₀ 1
  have hN₁ : Subsingleton (N₁.H 1) := ⟨fun x y => u.symm.injective (hN₀.elim _ _)⟩
  let j : (SheafOfModules.toSheaf X.ringCatSheaf).obj M ≅ N₁ :=
    (SheafOfModules.toSheaf X.ringCatSheaf).mapIso w
  have hj : Function.LeftInverse (Sheaf.H.map j.inv 1) (Sheaf.H.map j.hom 1) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, j.hom_inv_id, Sheaf.H.map_id_apply]
  exact ⟨fun x y => hj.injective (hN₁.elim _ _)⟩

end WP.AlgebraicGeometry.AffineH1
