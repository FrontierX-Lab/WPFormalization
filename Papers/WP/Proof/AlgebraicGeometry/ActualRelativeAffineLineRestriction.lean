import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeFundamentalBaseChange

/-! Actual affine relative line comparisons commute with étale restriction
of the same original affine ground. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra A T] [Algebra R T] [IsScalarTower R A T] [Algebra.Etale A T]

/-- The actual line presentation on the étale affine restriction. -/
def affineRestriction (L : ActualRelativeAffineCanonicalLine R A) : ActualRelativeAffineCanonicalLine R T := by
  cases L with
  | smooth h =>
    refine .smooth ?_
    let f := Spec.map (CommRingCat.ofHom (algebraMap A T))
    let g := Spec.map (CommRingCat.ofHom (algebraMap R A))
    let : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
    let : SmoothOfRelativeDimension 1 g := h
    have hfg : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A T).symm)
    rw [← hfg, ← zero_add 1]
    infer_instance
  | @nodal C B _ _ _ _ _ _ _ c =>
    exact .nodal C (T ⊗[A] B) (actualEtaleNodeAdjunction_baseChangedChart (A := A) (B := B) (T := T) c)

private abbrev κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A T

omit [Algebra.Etale A T] in
private theorem ext_affine {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module T N] {f g : T ⊗[A] M →ₗ[T] N} (h : ∀ t m, f (t ⊗ₜ[A] m) = g (t ⊗ₜ[A] m)) : f = g := by
  let : Module A N := Module.compHom N (algebraMap A T)
  let : IsScalarTower A T N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact TensorProduct.AlgebraTensorModule.ext h

/-- Scalar extension of the actual line module agrees with the indicated
line on the restricted affine ground and carries the original differential. -/
def affineRestrictionIso (L : ActualRelativeAffineCanonicalLine R A) :
    {e : T ⊗[A] L.coefficientModule ≃ₗ[T] (L.affineRestriction (T := T)).coefficientModule //
      e.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental) =
        (L.affineRestriction (T := T)).fundamental.comp (κ (R := R) (A := A) (T := T)).toLinearMap} := by
  cases L with
  | smooth h =>
    refine ⟨κ (R := R) (A := A) (T := T), ?_⟩
    apply ext_affine
    intro t x
    rfl
  | @nodal C B _ _ _ _ _ _ _ c =>
    let d := actualEtaleNodeAdjunction_baseChangedChart (A := A) (T := T) c
    let ec := recoveredAffineLineOfCechUnit_invariantKernel (actualEtaleNodeAdjunctionCechUnit (A := A) c)
      (actualEtaleNodeAdjunctionCechUnit_diag c) (actualEtaleNodeAdjunctionCechUnit_cocycle c)
    let ed := recoveredAffineLineOfCechUnit_invariantKernel (actualEtaleNodeAdjunctionCechUnit (A := T) d)
      (actualEtaleNodeAdjunctionCechUnit_diag d) (actualEtaleNodeAdjunctionCechUnit_cocycle d)
    let e := actualEtaleNodeAdjunctionInvariant_baseChange (A := A) (T := T) c
    refine ⟨TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) ec ≪≫ₗ e ≪≫ₗ ed.symm, ?_⟩
    apply ext_affine
    intro t ω
    apply ed.injective
    change ed (ed.symm (e (t ⊗ₜ[A] ec (ec.symm (actualEtaleNodeAdjunctionFundamental_invariant c ω))))) =
      ed (ed.symm (actualEtaleNodeAdjunctionFundamental_invariant d
        ((κ (R := R) (A := A) (T := T)) (t ⊗ₜ[A] ω))))
    simp only [LinearEquiv.apply_symm_apply]
    rw [show t ⊗ₜ[A] actualEtaleNodeAdjunctionFundamental_invariant c ω =
        t • ((1 : T) ⊗ₜ[A] actualEtaleNodeAdjunctionFundamental_invariant c ω) by simp [TensorProduct.smul_tmul'],
      show t ⊗ₜ[A] ω = t • ((1 : T) ⊗ₜ[A] ω) by simp [TensorProduct.smul_tmul'], map_smul, map_smul, map_smul]
    exact congrArg (fun x => t • x) (actualEtaleNodeAdjunctionInvariant_baseChange_fundamental (T := T) c ω)

/-- The original line restriction is the same sheaf on the actual affine
coefficient restriction. -/
def affineRestrictionSheafIso (L : ActualRelativeAffineCanonicalLine R A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A T)))).obj L.sheaf ≅
      (L.affineRestriction (T := T)).sheaf := by
  let f := CommRingCat.ofHom (algebraMap A T)
  let e : (ModuleCat.extendScalars f.hom).obj L.coefficientModule ≅
      (L.affineRestriction (T := T)).coefficientModule :=
    eqToIso (affineCoefficientExtension_obj (S := T) L.coefficientModule) ≪≫
      (L.affineRestrictionIso (T := T)).val.toModuleIso
  exact (MarkedCurves.affineAssociatedModuleBaseChangeIso f).app L.coefficientModule ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso e

/-- On a framed target the actual affine comparison is natural for
restriction of the original affine ground. -/
theorem compare_affineRestriction (L M : ActualRelativeAffineCanonicalLine R A)
    (targetFrame : T ≃ₗ[T] (M.affineRestriction (T := T)).coefficientModule) :
    (L.affineRestrictionIso (T := T)).val ≪≫ₗ
        (compare (L.affineRestriction (T := T)) (M.affineRestriction (T := T))).val =
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) (compare L M).val ≪≫ₗ
        (M.affineRestrictionIso (T := T)).val := by
  let L' := L.affineRestriction (T := T)
  let M' := M.affineRestriction (T := T)
  let eL := L.affineRestrictionIso (T := T)
  let eM := M.affineRestrictionIso (T := T)
  let e := compare L M
  let e' := compare L' M'
  let κ₀ := κ (R := R) (A := A) (T := T)
  let extend := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e.val
  have h : eL.val.symm ≪≫ₗ extend ≪≫ₗ eM.val = e'.val := by
    apply LinearEquiv.toLinearMap_injective
    apply L'.fundamental_comp_injective targetFrame
    apply LinearMap.ext
    intro ω
    obtain ⟨w, rfl⟩ := κ₀.surjective ω
    have hL := DFunLike.congr_fun eL.property w
    have hM := DFunLike.congr_fun eM.property w
    have hPreserve : extend (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental w) =
        TensorProduct.AlgebraTensorModule.lTensor T T M.fundamental w := by
      have hMaps : extend.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental) =
          TensorProduct.AlgebraTensorModule.lTensor T T M.fundamental := by
        apply TensorProduct.AlgebraTensorModule.ext
        intro t x
        exact congrArg (fun y => t ⊗ₜ[A] y) (DFunLike.congr_fun e.property x)
      exact DFunLike.congr_fun hMaps w
    change eL.val (TensorProduct.AlgebraTensorModule.lTensor T T L.fundamental w) =
      L'.fundamental (κ₀ w) at hL
    change eM.val (TensorProduct.AlgebraTensorModule.lTensor T T M.fundamental w) =
      M'.fundamental (κ₀ w) at hM
    change eM.val (extend (eL.val.symm (L'.fundamental (κ₀ w)))) = e'.val (L'.fundamental (κ₀ w))
    rw [← hL, LinearEquiv.symm_apply_apply, hPreserve, hM]
    have hE := DFunLike.congr_fun e'.property (κ₀ w)
    change e'.val (L'.fundamental (κ₀ w)) = M'.fundamental (κ₀ w) at hE
    rw [← hL] at hE
    exact hE.symm
  apply LinearEquiv.ext
  intro x
  have hx := DFunLike.congr_fun h (eL.val x)
  change eM.val (extend (eL.val.symm (eL.val x))) = e'.val (eL.val x) at hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx.symm

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
