import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalLineExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeSmoothDescent

/-! The recovered original affine canonical line recovers the actual
ordered native adjunction frame on its genuine étale node cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A C B : Type} [CommRing K] [CommRing A] [CommRing C] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Algebra.Etale A B] [Module.FaithfullyFlat A B]

private abbrev sourceLine (c : ActualAffineRelativeNodeChartMaps K C B) :
    ActualRelativeAffineCanonicalLine K A :=
  .nodal C B c

/-- On its actual faithfully flat étale node cover the original
canonical affine module is framed by the native adjunction unit. -/
def actualAffineNodalCanonicalNativeFrame (c : ActualAffineRelativeNodeChartMaps K C B) :
    B ⊗[A] (sourceLine (A := A) c).coefficientModule ≃ₗ[B] B :=
  recoveredAffineLineOfCechUnit_linearEquiv (actualEtaleNodeAdjunctionCechUnit (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_diag (A := A) c)
    (actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c)

set_option maxRecDepth 2300 in
set_option maxHeartbeats 1700000 in
-- Extend the invariant coefficient readout on pure tensors across the actual étale Kähler equivalence.
/-- The original canonical differential recovers its actual native
adjunction coefficient on the entire genuine étale node chart. -/
theorem actualAffineNodalCanonicalNativeFrame_fundamental
    (c : ActualAffineRelativeNodeChartMaps K C B) (ω : Ω[B⁄K]) :
    actualAffineNodalCanonicalNativeFrame (A := A) c
      ((sourceLine (A := A) c).extensionFundamental (T := B) ω) =
      actualAffineNodeDifferentialFrame c ω := by
  let L := sourceLine (A := A) c
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B
  let u := actualEtaleNodeAdjunctionCechUnit (A := A) c
  let hdiag := actualEtaleNodeAdjunctionCechUnit_diag (A := A) c
  let htriple := actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c
  let χ := actualAffineNodeDifferentialFrame c
  let e := actualAffineNodalCanonicalNativeFrame (A := A) c
  have hOne (x : Ω[A⁄K]) : e ((1 : B) ⊗ₜ[A] L.fundamental x) = χ (κ ((1 : B) ⊗ₜ[A] x)) := by
    change recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple
      ((1 : B) ⊗ₜ[A] L.fundamental x) = _
    rw [recoveredAffineLineOfCechUnit_invariantKernel_one_tmul]
    change ((recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple)
      ((recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple).symm
        (actualEtaleNodeAdjunctionFundamental_invariant c x)) : B) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hB : e.toLinearMap.comp (AlgebraTensorModule.lTensor B B L.fundamental) =
      χ.comp κ.toLinearMap := by
    apply AlgebraTensorModule.ext
    intro b x
    change e (b ⊗ₜ[A] L.fundamental x) = χ (κ (b ⊗ₜ[A] x))
    have h₁ : b ⊗ₜ[A] L.fundamental x = b • ((1 : B) ⊗ₜ[A] L.fundamental x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h₂ : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h₁, h₂, map_smul, map_smul, map_smul, hOne]
  have h := DFunLike.congr_fun hB (κ.symm ω)
  change e ((AlgebraTensorModule.lTensor B B L.fundamental) (κ.symm ω)) =
    χ (κ (κ.symm ω)) at h
  rwa [LinearEquiv.apply_symm_apply] at h

end WP.AlgebraicGeometry.MarkedCurves
