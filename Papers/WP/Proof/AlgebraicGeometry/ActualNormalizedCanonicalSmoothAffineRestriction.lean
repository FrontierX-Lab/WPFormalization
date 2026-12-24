import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalTransportedFrameUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleDifferentialMapDetection

/-! The exact original fundamental equations characterize the
normalized affine conductor comparison on its smooth portion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K A R S : Type) [Field K] [CommRing A] [CommRing R] [CommRing S]
  [Algebra K A] [Algebra K R] [Algebra K S] [Algebra A R] [Algebra A S] [Algebra R S]
  [IsScalarTower K A R] [IsScalarTower K A S] [IsScalarTower K R S] [IsScalarTower A R S]
  [Algebra.Etale A S] [Algebra.Etale R S]

set_option maxRecDepth 2300 in
set_option maxHeartbeats 1850000 in
-- Read original derivations on the two true affine rings and test their exact étale extension.
omit [IsScalarTower K A R] in
/-- Over a genuine affine open of the smooth original locus, the
normalized conductor comparison equals the actual original canonical
comparison multiplied by the literal conductor coefficient. -/
theorem actualNormalizedCanonicalAffineComparison_smoothRestriction
    (L : ActualRelativeAffineCanonicalLine K A)
    (hSmooth : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K S))))
    (F : S ≃ₗ[S] Ω[S⁄K]) (c : R) (E : R ⊗[A] L.coefficientModule ≃ₗ[R] Ω[R⁄K])
    (hD : ∀ x : A,
      E ((1 : R) ⊗ₜ[A] L.fundamental (D K A x)) = c • D K R (algebraMap A R x)) :
    let α := (AlgebraTensorModule.cancelBaseChange A R S S L.coefficientModule).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl S S) E ≪≫ₗ
      tensorKaehlerEquivOfFormallyEtale K R S
    let β := (L.extensionCompare (T := S) (.smooth hSmooth)).val ≪≫ₗ TensorProduct.lid S Ω[S⁄K]
    α.toLinearMap = algebraMap R S c • β.toLinearMap := by
  let Ls : ActualRelativeAffineCanonicalLine K S := .smooth hSmooth
  let ρ := AlgebraTensorModule.cancelBaseChange A R S S L.coefficientModule
  let κ := tensorKaehlerEquivOfFormallyEtale K R S
  let α := ρ.symm ≪≫ₗ AlgebraTensorModule.congr (LinearEquiv.refl S S) E ≪≫ₗ κ
  let β := (L.extensionCompare (T := S) Ls).val ≪≫ₗ TensorProduct.lid S Ω[S⁄K]
  let s := algebraMap R S c
  let μ := L.extensionFundamental (T := S)
  change α.toLinearMap = s • β.toLinearMap
  apply L.extensionFundamental_comp_injective F
  apply actualEtaleDifferentialMap_eq_of_ground_D (A := A)
  intro x
  let d := D K S (algebraMap A S x)
  have hμ : μ d = (1 : S) ⊗ₜ[A] L.fundamental (D K A x) := by
    change (AlgebraTensorModule.lTensor S S L.fundamental)
      ((tensorKaehlerEquivOfFormallyEtale K A S).symm (D K S (algebraMap A S x))) = _
    rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, AlgebraTensorModule.lTensor_tmul]
  have hβ : β (μ d) = d := by
    have H := DFunLike.congr_fun (L.extensionCompare (T := S) Ls).property d
    change β (μ d) = _
    change (TensorProduct.lid S Ls.coefficientModule)
      ((L.extensionCompare (T := S) Ls).val (μ d)) = _
    rw [show (L.extensionCompare (T := S) Ls).val (μ d) =
      Ls.extensionFundamental (T := S) d from H]
    exact DFunLike.congr_fun (Ls.extensionFundamental_sameRing) d
  change α (μ d) = s • β (μ d)
  rw [hβ, hμ]
  change κ (AlgebraTensorModule.congr (LinearEquiv.refl S S) E
    (ρ.symm ((1 : S) ⊗ₜ[A] L.fundamental (D K A x)))) = s • d
  rw [AlgebraTensorModule.cancelBaseChange_symm_tmul, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, hD, ← TensorProduct.smul_tmul]
  have ht : (c • (1 : S)) ⊗ₜ[R] D K R (algebraMap A R x) =
      s • ((1 : S) ⊗ₜ[R] D K R (algebraMap A R x)) := by
    rw [TensorProduct.smul_tmul', Algebra.smul_def]
    rfl
  have hd : (1 : S) ⊗ₜ[R] D K R (algebraMap A R x) = κ.symm d := by
    change _ = κ.symm (D K S (algebraMap A S x))
    rw [IsScalarTower.algebraMap_apply A R S, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rw [ht, hd, κ.map_smul, κ.apply_symm_apply]

end WP.AlgebraicGeometry.MarkedCurves
