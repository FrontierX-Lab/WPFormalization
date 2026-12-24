import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalComparisonScalarBaseChange

/-! Transport the canonical comparison of scalar-extended coefficients
through the actual original and changed affine restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

section OriginalRefinement

variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  [Algebra R A] [Algebra R T] [Algebra A T] [IsScalarTower R A T] [Algebra.Etale A T]

private theorem etaleDifferential_tmul_one (a : A) :
    tensorKaehlerEquivOfFormallyEtale R A T ((1 : T) ⊗ₜ[A] D R A a) =
      D R T (algebraMap A T a) := by
  apply (tensorKaehlerEquivOfFormallyEtale R A T).symm.injective
  rw [LinearEquiv.symm_apply_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The actual affine restriction carries the original fundamental
differential of each coefficient to its image on the refined chart. -/
theorem affineRestrictionIso_fundamental_algebraMap (L : ActualRelativeAffineCanonicalLine R A)
    (a : A) :
    (L.affineRestrictionIso (T := T)).val (1 ⊗ₜ[A] L.fundamental (D R A a)) =
      (L.affineRestriction (T := T)).fundamental (D R T (algebraMap A T a)) := by
  have h := DFunLike.congr_fun (L.affineRestrictionIso (T := T)).property ((1 : T) ⊗ₜ[A] D R A a)
  change (L.affineRestrictionIso (T := T)).val (1 ⊗ₜ[A] L.fundamental (D R A a)) =
    (L.affineRestriction (T := T)).fundamental
      (tensorKaehlerEquivOfFormallyEtale R A T ((1 : T) ⊗ₜ[A] D R A a)) at h
  rwa [etaleDifferential_tmul_one] at h

private theorem etaleDifferential_span :
    Submodule.span T (Set.range (fun a : A => D R T (algebraMap A T a))) = ⊤ := by
  let ψ : A → T ⊗[A] Ω[A⁄R] := fun a => 1 ⊗ₜ[A] D R A a
  have hψ : Submodule.span T (Set.range ψ) = ⊤ := by
    have he : Set.range ψ = TensorProduct.mk A T Ω[A⁄R] 1 '' Set.range (D R A) :=
      Set.range_comp (TensorProduct.mk A T Ω[A⁄R] 1) (D R A)
    rw [he, ← Submodule.baseChange_span, span_range_derivation, Submodule.baseChange_top]
  let e := tensorKaehlerEquivOfFormallyEtale R A T
  have h : Set.range (fun a : A => D R T (algebraMap A T a)) = e.toLinearMap '' Set.range ψ := by
    rw [← Set.range_comp]
    apply congrArg Set.range
    funext a
    exact (etaleDifferential_tmul_one (R := R) (T := T) a).symm
  rw [h, ← Submodule.map_span, hψ, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

end OriginalRefinement

variable {R S A B T U : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [CommRing T] [CommRing U] [Algebra R A] [Algebra S B] [Algebra A B]
  [Algebra R T] [Algebra A T] [Algebra S U] [Algebra A U] [Algebra B U] [Algebra T U]
  [IsScalarTower R A T] [IsScalarTower S B U] [IsScalarTower A T U] [IsScalarTower A B U]
  [Algebra.Etale A T] [Algebra.Etale B U]
  {L : ActualRelativeAffineCanonicalLine R A} {L' : ActualRelativeAffineCanonicalLine S B}

/-- The scalar coefficient comparison on the actual affine refinement,
reassociating the two successive changes of coefficients. -/
def refineScalarChangeCoefficient
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule) :
    U ⊗[T] (L.affineRestriction (T := T)).coefficientModule ≃ₗ[U]
      (L'.affineRestriction (T := U)).coefficientModule :=
  let unit := LinearEquiv.refl U U
  AlgebraTensorModule.congr unit (L.affineRestrictionIso (T := T)).val.symm ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange A T U U L.coefficientModule ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange A B U U L.coefficientModule).symm ≪≫ₗ
    AlgebraTensorModule.congr unit e ≪≫ₗ (L'.affineRestrictionIso (T := U)).val

/-- On actual refined coefficient tensors, the comparison acts by
the original scalar comparison and the actual restriction map. -/
theorem refineScalarChangeCoefficient_tmul
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule)
    (u : U) (t : T) (m : L.coefficientModule) :
    refineScalarChangeCoefficient (T := T) (U := U) e
        (u ⊗ₜ[T] (L.affineRestrictionIso (T := T)).val (t ⊗ₜ[A] m)) =
      (L'.affineRestrictionIso (T := U)).val
        (((algebraMap T U t) * u) ⊗ₜ[B] e (1 ⊗ₜ[A] m)) := by
  simp only [refineScalarChangeCoefficient, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, AlgebraTensorModule.cancelBaseChange_tmul,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, Algebra.smul_def]

/-- Transport and actual affine refinement preserve the same normalized
frame vector. -/
theorem refineScalarChangeCoefficient_frame_one
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule)
    (frame : A ≃ₗ[A] L.coefficientModule) :
    refineScalarChangeCoefficient (T := T) (U := U) e
        (1 ⊗ₜ[T] (extensionFrame (T := T) frame ≪≫ₗ (L.affineRestrictionIso (T := T)).val) 1) =
      (extensionFrame (T := U) (extensionFrame (T := B) frame ≪≫ₗ e) ≪≫ₗ
        (L'.affineRestrictionIso (T := U)).val) 1 := by
  simp only [LinearEquiv.trans_apply, extensionFrame_apply, refineScalarChangeCoefficient_tmul,
    map_one, one_mul]

variable [Algebra R S] [Algebra R B] [Algebra R U]
  [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
  [IsScalarTower R S U] [IsScalarTower R T U] [Algebra.IsPushout R S T U]

/-- The actual refined comparison preserves the full original
fundamental differential after arbitrary scalar change. -/
theorem refineScalarChangeCoefficient_preservesFundamental
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule)
    (he : PreservesBaseChangedFundamental L L' e) :
    PreservesBaseChangedFundamental (L.affineRestriction (T := T)) (L'.affineRestriction (T := U))
      (refineScalarChangeCoefficient (T := T) (U := U) e) := by
  let E := refineScalarChangeCoefficient (T := T) (U := U) e
  let D₀ := (L.affineRestriction (T := T)).fundamental
  let D₁ := (L'.affineRestriction (T := U)).fundamental
  let q := tensorKaehlerEquiv R S T U
  let f := E.toLinearMap.comp (AlgebraTensorModule.lTensor U U D₀)
  let g := D₁.comp q.toLinearMap
  let : Module T (L'.affineRestriction (T := U)).coefficientModule :=
    Module.compHom _ (algebraMap T U)
  let : IsScalarTower T U (L'.affineRestriction (T := U)).coefficientModule :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hD (a : A) :
      E (1 ⊗ₜ[T] D₀ (D R T (algebraMap A T a))) =
        D₁ (D S U (algebraMap T U (algebraMap A T a))) := by
    have ha : e ((1 : B) ⊗ₜ[A] L.fundamental (D R A a)) =
        L'.fundamental (D S B (algebraMap A B a)) := by
      have h := DFunLike.congr_fun he ((1 : B) ⊗ₜ[A] D R A a)
      change e ((1 : B) ⊗ₜ[A] L.fundamental (D R A a)) =
        L'.fundamental (tensorKaehlerEquiv R S A B ((1 : B) ⊗ₜ[A] D R A a)) at h
      simpa only [tensorKaehlerEquiv_tmul_D, one_smul] using h
    have hMap : algebraMap B U (algebraMap A B a) = algebraMap T U (algebraMap A T a) := by
      rw [← IsScalarTower.algebraMap_apply A B U, ← IsScalarTower.algebraMap_apply A T U]
    change refineScalarChangeCoefficient (T := T) (U := U) e
      (1 ⊗ₜ[T] (L.affineRestriction (T := T)).fundamental (D R T (algebraMap A T a))) =
      (L'.affineRestriction (T := U)).fundamental (D S U (algebraMap T U (algebraMap A T a)))
    rw [← affineRestrictionIso_fundamental_algebraMap L,
      refineScalarChangeCoefficient_tmul, map_one, one_mul, ha,
      affineRestrictionIso_fundamental_algebraMap, hMap]
  change f = g
  apply AlgebraTensorModule.ext
  intro u ω
  let i : Ω[T⁄R] →ₗ[T] U ⊗[T] Ω[T⁄R] := TensorProduct.mk T U _ u
  have h : f.restrictScalars T ∘ₗ i = g.restrictScalars T ∘ₗ i := by
    apply LinearMap.ext_on_range (etaleDifferential_span (R := R) (A := A) (T := T))
    intro a
    change E (u ⊗ₜ[T] D₀ (D R T (algebraMap A T a))) =
      D₁ (q (u ⊗ₜ[T] D R T (algebraMap A T a)))
    rw [show q (u ⊗ₜ[T] D R T (algebraMap A T a)) =
      u • D S U (algebraMap T U (algebraMap A T a)) from tensorKaehlerEquiv_tmul_D _ _ _ _ _ _,
      map_smul, ← hD a, ← map_smul]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact DFunLike.congr_fun h ω

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
