import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineLineRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeDifferentialRestriction

/-! The actual affine canonical comparisons are compatible with successive
coefficient restrictions over the original curve base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

open TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A B T U : Type} [CommRing R] [CommRing A] [CommRing B]
  [CommRing T] [CommRing U] [Algebra R A] [Algebra R B] [Algebra R T] [Algebra R U]
  [Algebra A T] [Algebra B T] [Algebra A U] [Algebra B U] [Algebra T U]
  [IsScalarTower R A T] [IsScalarTower R B T] [IsScalarTower R A U] [IsScalarTower R B U]
  [IsScalarTower R T U] [IsScalarTower A T U] [IsScalarTower B T U]
  [Algebra.Etale A T] [Algebra.Etale B T] [Algebra.Etale A U] [Algebra.Etale B U] [Algebra.Etale T U]

private abbrev κ (R A T : Type) [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    [Algebra A T] [IsScalarTower R A T] [Algebra.Etale A T] :=
  KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T

/-- The fundamental differential read directly in the extension of
the original coefficient module. -/
def extensionFundamental (L : ActualRelativeAffineCanonicalLine R A) :
    Ω[T⁄R] →ₗ[T] T ⊗[A] L.coefficientModule :=
  (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental).comp (κ R A T).symm.toLinearMap

/-- The original affine comparison read in the two actual coefficient
extensions to the same affine ground. -/
def extensionCompare (L : ActualRelativeAffineCanonicalLine R A) (M : ActualRelativeAffineCanonicalLine R B) :
    {e : T ⊗[A] L.coefficientModule ≃ₗ[T] T ⊗[B] M.coefficientModule //
      e.toLinearMap.comp (L.extensionFundamental (T := T)) = M.extensionFundamental (T := T)} := by
  let eL := L.affineRestrictionIso (T := T)
  let eM := M.affineRestrictionIso (T := T)
  let e := compare (L.affineRestriction (T := T)) (M.affineRestriction (T := T))
  refine ⟨eL.val ≪≫ₗ e.val ≪≫ₗ eM.val.symm, ?_⟩
  apply LinearMap.ext
  intro ω
  have hL := DFunLike.congr_fun eL.property ((κ R A T).symm ω)
  have hM := DFunLike.congr_fun eM.property ((κ R B T).symm ω)
  have h := DFunLike.congr_fun e.property ω
  change e.val ((L.affineRestriction (T := T)).fundamental ω) =
    (M.affineRestriction (T := T)).fundamental ω at h
  change eL.val (L.extensionFundamental (T := T) ω) =
      (L.affineRestriction (T := T)).fundamental ((κ R A T) ((κ R A T).symm ω)) at hL
  change eM.val (M.extensionFundamental (T := T) ω) =
      (M.affineRestriction (T := T)).fundamental ((κ R B T) ((κ R B T).symm ω)) at hM
  change eM.val.symm (e.val (eL.val (L.extensionFundamental (T := T) ω))) = M.extensionFundamental (T := T) ω
  simp only [LinearEquiv.apply_symm_apply] at hL hM
  rw [hL, h, ← hM, LinearEquiv.symm_apply_apply]

/-- The literal extended fundamental differential uniquely determines a
map to any framed module on the actual coefficient restriction. -/
theorem extensionFundamental_comp_injective (L : ActualRelativeAffineCanonicalLine R A)
    {M : Type} [AddCommGroup M] [Module T M] (frame : T ≃ₗ[T] M) :
    Function.Injective (fun f : T ⊗[A] L.coefficientModule →ₗ[T] M =>
      f.comp (L.extensionFundamental (T := T))) := by
  let L' := L.affineRestriction (T := T)
  let e := L.affineRestrictionIso (T := T)
  intro f g h
  have he (ω : Ω[T⁄R]) : e.val (L.extensionFundamental (T := T) ω) = L'.fundamental ω := by
    have h₀ := DFunLike.congr_fun e.property ((κ R A T).symm ω)
    change e.val (L.extensionFundamental (T := T) ω) = L'.fundamental ((κ R A T) ((κ R A T).symm ω)) at h₀
    rwa [LinearEquiv.apply_symm_apply] at h₀
  have hh : f.comp e.val.symm.toLinearMap = g.comp e.val.symm.toLinearMap := by
    apply L'.fundamental_comp_injective frame
    apply LinearMap.ext
    intro ω
    change f (e.val.symm (L'.fundamental ω)) = g (e.val.symm (L'.fundamental ω))
    rw [← he ω, LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun h ω
  apply LinearMap.ext
  intro m
  have h₀ := DFunLike.congr_fun hh (e.val m)
  change f (e.val.symm (e.val m)) = g (e.val.symm (e.val m)) at h₀
  rwa [LinearEquiv.symm_apply_apply] at h₀

/-- Successive restriction of the actual extended differential is
the same as the direct coefficient restriction. -/
theorem extensionFundamental_cancelBaseChange (L : ActualRelativeAffineCanonicalLine R A) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule).toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.lTensor U U (L.extensionFundamental (T := T))) =
    (L.extensionFundamental (T := U)).comp (κ R T U).toLinearMap := by
  let ext := TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule
  let eΩ := TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U Ω[A⁄R]
  have hcancel : e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U ext) =
      (TensorProduct.AlgebraTensorModule.lTensor U U L.fundamental).comp eΩ.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro u z
    have h (u : U) :
        ((e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U ext)).restrictScalars T).comp
            (TensorProduct.mk T U (T ⊗[A] Ω[A⁄R]) u) =
        (((TensorProduct.AlgebraTensorModule.lTensor U U L.fundamental).comp eΩ.toLinearMap).restrictScalars T).comp
            (TensorProduct.mk T U (T ⊗[A] Ω[A⁄R]) u) := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro t ω
      simp [e, eΩ, ext]
    exact DFunLike.congr_fun (h u) z
  apply TensorProduct.AlgebraTensorModule.ext
  intro u ω
  obtain ⟨w, rfl⟩ := (κ R A T).surjective ω
  have hc := DFunLike.congr_fun (actualRelativeDifferentialEtaleTensor_comp
    (R := R) (A := A) (T := T) (U := U)) (u ⊗ₜ[T] w)
  change (κ R A U) (eΩ (u ⊗ₜ[T] w)) = (κ R T U) (u ⊗ₜ[T] (κ R A T) w) at hc
  change e (u ⊗ₜ[T] ext ((κ R A T).symm ((κ R A T) w))) =
    (TensorProduct.AlgebraTensorModule.lTensor U U L.fundamental) ((κ R A U).symm ((κ R T U) (u ⊗ₜ[T] (κ R A T) w)))
  rw [LinearEquiv.symm_apply_apply, ← hc, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hcancel (u ⊗ₜ[T] w)

/-- The map between the two exact affine extensions restricts to the
direct comparison on any framed further affine restriction. -/
theorem extensionCompare_cancelBaseChange (L : ActualRelativeAffineCanonicalLine R A)
    (M : ActualRelativeAffineCanonicalLine R B)
    (frame : U ≃ₗ[U] U ⊗[B] M.coefficientModule) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule) ≪≫ₗ
      (L.extensionCompare (T := U) M).val =
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) (L.extensionCompare (T := T) M).val ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule := by
  let a := TensorProduct.AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule
  let b := TensorProduct.AlgebraTensorModule.cancelBaseChange B T U U M.coefficientModule
  let f := L.extensionCompare (T := T) M
  let g := L.extensionCompare (T := U) M
  let e := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) f.val
  have h : a.symm ≪≫ₗ e ≪≫ₗ b = g.val := by
    apply LinearEquiv.toLinearMap_injective
    apply L.extensionFundamental_comp_injective frame
    apply LinearMap.ext
    intro ω
    obtain ⟨w, rfl⟩ := (κ R T U).surjective ω
    have hL := DFunLike.congr_fun (L.extensionFundamental_cancelBaseChange (T := T) (U := U)) w
    have hM := DFunLike.congr_fun (M.extensionFundamental_cancelBaseChange (T := T) (U := U)) w
    have hcompare : e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor U U (L.extensionFundamental (T := T))) =
        TensorProduct.AlgebraTensorModule.lTensor U U (M.extensionFundamental (T := T)) := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro u x
      change (u ⊗ₜ[T] f.val (L.extensionFundamental (T := T) x)) =
        u ⊗ₜ[T] M.extensionFundamental (T := T) x
      exact congrArg (fun y => u ⊗ₜ[T] y) (DFunLike.congr_fun f.property x)
    change a (TensorProduct.AlgebraTensorModule.lTensor U U (L.extensionFundamental (T := T)) w) =
        L.extensionFundamental (T := U) ((κ R T U) w) at hL
    change b (TensorProduct.AlgebraTensorModule.lTensor U U (M.extensionFundamental (T := T)) w) =
        M.extensionFundamental (T := U) ((κ R T U) w) at hM
    change b (e (a.symm (L.extensionFundamental (T := U) ((κ R T U) w)))) =
        g.val (L.extensionFundamental (T := U) ((κ R T U) w))
    rw [← hL, LinearEquiv.symm_apply_apply, show e (TensorProduct.AlgebraTensorModule.lTensor U U
      (L.extensionFundamental (T := T)) w) = _ from DFunLike.congr_fun hcompare w, hM, hL]
    exact (DFunLike.congr_fun g.property ((κ R T U) w)).symm
  apply LinearEquiv.ext
  intro z
  have hz := DFunLike.congr_fun h (a z)
  change b (e (a.symm (a z))) = g.val (a z) at hz
  rw [LinearEquiv.symm_apply_apply] at hz
  exact hz.symm

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
