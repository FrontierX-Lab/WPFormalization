import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCanonicalAffineBaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! Comparison of genuine smooth or nodal affine canonical presentations
commutes with scalar extension preserving the fundamental differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra S B] [Algebra A B] [Algebra R B]
  [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]

/-- The coefficient equivalence identifies the scalar extension of the original
fundamental differential with the new fundamental differential. -/
def PreservesBaseChangedFundamental (L : ActualRelativeAffineCanonicalLine R A)
    (L' : ActualRelativeAffineCanonicalLine S B)
    (e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule) : Prop :=
  e.toLinearMap.comp (AlgebraTensorModule.lTensor B B L.fundamental) =
    L'.fundamental.comp (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap

/-- The agreement of fundamental differentials can be checked on the
base changes of the original differential generators. -/
theorem preservesBaseChangedFundamental_of_derivatives
    {L : ActualRelativeAffineCanonicalLine R A} {L' : ActualRelativeAffineCanonicalLine S B}
    {e : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule}
    (h : ∀ x : A, e (1 ⊗ₜ[A] L.fundamental (KaehlerDifferential.D R A x)) =
      L'.fundamental (KaehlerDifferential.D S B (algebraMap A B x))) :
    PreservesBaseChangedFundamental L L' e := by
  let f := e.toLinearMap.comp (AlgebraTensorModule.lTensor B B L.fundamental)
  let g := L'.fundamental.comp (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap
  let : Module A L'.coefficientModule := Module.compHom _ (algebraMap A B)
  let : IsScalarTower A B L'.coefficientModule :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change f = g
  apply AlgebraTensorModule.ext
  intro b ω
  let i : Ω[A⁄R] →ₗ[A] B ⊗[A] Ω[A⁄R] := TensorProduct.mk A B _ b
  have he : f.restrictScalars A ∘ₗ i = g.restrictScalars A ∘ₗ i := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R A)
    intro x
    change e (b ⊗ₜ[A] L.fundamental (KaehlerDifferential.D R A x)) =
      L'.fundamental (KaehlerDifferential.tensorKaehlerEquiv R S A B
        (b ⊗ₜ[A] KaehlerDifferential.D R A x))
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, map_smul, ← h x, ← map_smul]
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact DFunLike.congr_fun he ω

/-- The actual smooth scalar comparison preserves the whole fundamental map. -/
theorem smoothBaseChangeCoefficient_preservesFundamental
    (h : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    PreservesBaseChangedFundamental (ActualRelativeAffineCanonicalLine.smooth h)
      (smoothBaseChange (S := S) (B := B) h) (smoothBaseChangeCoefficient h) :=
  preservesBaseChangedFundamental_of_derivatives fun x => by
    simpa only [one_smul] using smoothBaseChangeCoefficient_fundamental (S := S) h (1 : B) x

/-- Scalar extension commutes with the canonical comparison of any two
genuine affine presentations, including a smooth and a nodal presentation
on an overlap. The new target is equipped with its actual rank-one frame. -/
theorem compare_scalarBaseChange
    {L M : ActualRelativeAffineCanonicalLine R A} {L' M' : ActualRelativeAffineCanonicalLine S B}
    (eL : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule)
    (eM : B ⊗[A] M.coefficientModule ≃ₗ[B] M'.coefficientModule)
    (hL : PreservesBaseChangedFundamental L L' eL)
    (hM : PreservesBaseChangedFundamental M M' eM)
    (frame : B ≃ₗ[B] M'.coefficientModule) :
    eL ≪≫ₗ (compare L' M').val =
      AlgebraTensorModule.congr (LinearEquiv.refl B B) (compare L M).val ≪≫ₗ eM := by
  let E := AlgebraTensorModule.congr (LinearEquiv.refl B B) (compare L M).val
  let q := KaehlerDifferential.tensorKaehlerEquiv R S A B
  have hE : E.toLinearMap.comp (AlgebraTensorModule.lTensor B B L.fundamental) =
      AlgebraTensorModule.lTensor B B M.fundamental := by
    apply AlgebraTensorModule.ext
    intro b ω
    change b ⊗ₜ[A] (compare L M).val (L.fundamental ω) = b ⊗ₜ[A] M.fundamental ω
    exact congrArg (fun z => b ⊗ₜ[A] z) (DFunLike.congr_fun (compare L M).property ω)
  let comparison := eL.symm ≪≫ₗ E ≪≫ₗ eM
  have hc : (compare L' M').val = comparison := by
    apply LinearEquiv.toLinearMap_injective
    apply fundamental_comp_injective L' frame
    apply LinearMap.ext
    intro ω
    obtain ⟨z, rfl⟩ := q.surjective ω
    have hLz : eL ((AlgebraTensorModule.lTensor B B L.fundamental) z) =
        L'.fundamental (q z) := DFunLike.congr_fun hL z
    have hMz : eM ((AlgebraTensorModule.lTensor B B M.fundamental) z) =
        M'.fundamental (q z) := DFunLike.congr_fun hM z
    have hEz : E ((AlgebraTensorModule.lTensor B B L.fundamental) z) =
        (AlgebraTensorModule.lTensor B B M.fundamental) z := DFunLike.congr_fun hE z
    change (compare L' M').val (L'.fundamental (q z)) =
      eM (E (eL.symm (L'.fundamental (q z))))
    rw [← hLz, LinearEquiv.symm_apply_apply, hEz, hMz, hLz]
    exact DFunLike.congr_fun (compare L' M').property (q z)
  rw [hc]
  ext z
  exact (congrArg (fun w => eM (E w)) (eL.symm_apply_apply z))

/-- The normalized coefficient of the comparison in any two transported
rank-one frames is the image of the original coefficient. -/
theorem compare_scalarBaseChange_coefficient
    {L M : ActualRelativeAffineCanonicalLine R A} {L' M' : ActualRelativeAffineCanonicalLine S B}
    (eL : B ⊗[A] L.coefficientModule ≃ₗ[B] L'.coefficientModule)
    (eM : B ⊗[A] M.coefficientModule ≃ₗ[B] M'.coefficientModule)
    (hL : PreservesBaseChangedFundamental L L' eL)
    (hM : PreservesBaseChangedFundamental M M' eM)
    (aL : A ≃ₗ[A] L.coefficientModule) (aM : A ≃ₗ[A] M.coefficientModule)
    (bL : B ≃ₗ[B] L'.coefficientModule) (bM : B ≃ₗ[B] M'.coefficientModule)
    (hbL : eL (1 ⊗ₜ[A] aL 1) = bL 1)
    (hbM : eM (1 ⊗ₜ[A] aM 1) = bM 1) :
    bM.symm ((compare L' M').val (bL 1)) =
      algebraMap A B (aM.symm ((compare L M).val (aL 1))) := by
  let r := aM.symm ((compare L M).val (aL 1))
  have ha : (compare L M).val (aL 1) = r • aM 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  have hc := DFunLike.congr_fun (compare_scalarBaseChange eL eM hL hM bM)
    (1 ⊗ₜ[A] aL 1)
  change (compare L' M').val (eL (1 ⊗ₜ[A] aL 1)) =
    eM (1 ⊗ₜ[A] (compare L M).val (aL 1)) at hc
  rw [hbL, ha] at hc
  have ht : (1 : B) ⊗ₜ[A] (r • aM 1) = (algebraMap A B r) • ((1 : B) ⊗ₜ[A] aM 1) := by
    rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul]
  rw [ht, map_smul, hbM, ← map_smul, smul_eq_mul, mul_one] at hc
  rw [hc, LinearEquiv.symm_apply_apply]

end WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
