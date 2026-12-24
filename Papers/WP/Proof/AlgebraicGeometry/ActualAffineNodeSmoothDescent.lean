import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionFundamentalDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeSmoothLineComparison
import Papers.WP.Proof.AlgebraicGeometry.AffineCoactionInvariantReadout

/-! On the original smooth affine ground the actual descended nodal
adjunction identifies with the original relative Kähler sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory TensorProduct KaehlerDifferential
open scoped AlgebraicGeometry TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

/-- The original cover frame reads the same coefficients as the literal
invariant kernel of a normalized affine line. -/
theorem recoveredAffineLineOfCechUnit_invariantKernel_one_tmul
    (u : (B ⊗[A] B)ˣ)
    (hdiag : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
    (htriple : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
      affineLineCech₁₃ (u : B ⊗[A] B))
    (m : recoveredAffineLineOfCechUnit u hdiag htriple) :
    recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple ((1 : B) ⊗ₜ[A] m) =
      ((recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple) m : B) := by
  let D := affineLineCoactionOfCechUnit u hdiag htriple
  let j := eqToIso D.property
  change j.hom (recoveredAffineModule_linearEquiv D.val ((1 : B) ⊗ₜ[A] m)) =
    j.hom ((recoveredAffineModule_invariantKernel D.val m).val)
  rw [recoveredAffineModule_linearEquiv_one_tmul]

namespace UniversalSmoothing

variable {R C : Type} [CommRing R] [CommRing C]
  [Algebra R A] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]

/-- On a smooth overlap the native coefficient of the fundamental map
is itself a linear equivalence. -/
def actualAffineNodeDifferentialFrameEquiv [Algebra.FormallySmooth R B]
    (c : ActualAffineRelativeNodeChartMaps R C B) : Ω[B⁄R] ≃ₗ[B] B :=
  (actualEtaleNodeAdjunctionAffineSmoothIso c).toLinearEquiv ≪≫ₗ
    (actualEtaleNodeAdjunctionAffineFrame c).symm.toLinearEquiv

/-- Over the original smooth affine ground the descended fundamental
differential is the canonical isomorphism to the nodal line. -/
def actualEtaleNodeAdjunctionFundamental_smoothIso [Algebra.FormallySmooth R A]
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    Ω[A⁄R] ≃ₗ[A] recoveredAffineLineOfCechUnit (actualEtaleNodeAdjunctionCechUnit (A := A) c)
      (actualEtaleNodeAdjunctionCechUnit_diag (A := A) c) (actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c) := by
  letI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  let u := actualEtaleNodeAdjunctionCechUnit (A := A) c
  let hdiag := actualEtaleNodeAdjunctionCechUnit_diag (A := A) c
  let htriple := actualEtaleNodeAdjunctionCechUnit_cocycle (A := A) c
  let L := recoveredAffineLineOfCechUnit u hdiag htriple
  let φ : Ω[A⁄R] →ₗ[A] L := actualEtaleNodeAdjunctionFundamental_descended c
  let frame := recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  let χ := actualAffineNodeDifferentialFrameEquiv c
  have hχ : ∀ ω, χ ω = actualAffineNodeDifferentialFrame c ω := fun _ => rfl
  have hOne (ω : Ω[A⁄R]) : frame ((1 : B) ⊗ₜ[A] φ ω) = χ (κ ((1 : B) ⊗ₜ[A] ω)) := by
    change recoveredAffineLineOfCechUnit_linearEquiv u hdiag htriple ((1 : B) ⊗ₜ[A] φ ω) = _
    rw [recoveredAffineLineOfCechUnit_invariantKernel_one_tmul, hχ]
    change ((recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple)
      ((recoveredAffineLineOfCechUnit_invariantKernel u hdiag htriple).symm
        (actualEtaleNodeAdjunctionFundamental_invariant c ω)) : B) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hB : frame.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor B B φ) =
      (κ ≪≫ₗ χ).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b ω
    change frame (b ⊗ₜ[A] φ ω) = (κ ≪≫ₗ χ) (b ⊗ₜ[A] ω)
    rw [show b ⊗ₜ[A] φ ω = b • ((1 : B) ⊗ₜ[A] φ ω) by simp [TensorProduct.smul_tmul'],
      show b ⊗ₜ[A] ω = b • ((1 : B) ⊗ₜ[A] ω) by simp [TensorProduct.smul_tmul'], map_smul, map_smul]
    exact congrArg (fun z => b • z) (hOne ω)
  have hBij : Function.Bijective (φ.lTensor B) := by
    change Function.Bijective (TensorProduct.AlgebraTensorModule.lTensor B B φ)
    have hComp : Function.Bijective
        (frame.toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor B B φ)) := hB.symm ▸ (κ ≪≫ₗ χ).bijective
    change Function.Bijective (frame ∘ (TensorProduct.AlgebraTensorModule.lTensor B B φ)) at hComp
    exact Function.Bijective.of_comp_left hComp frame.injective
  exact LinearEquiv.ofBijective φ ((Module.FaithfullyFlat.lTensor_bijective_iff_bijective A B φ).mp hBij)

/-- The two original line sheaves agree on the actual smooth affine overlap. -/
def actualAffineNodeSmoothLineComparison_descended [Algebra.FormallySmooth R A]
    (c : ActualAffineRelativeNodeChartMaps R C B) :
    actualEtaleNodeAdjunctionCechSheaf (A := A) c ≅ actualSmoothAffineKaehlerLine (R := R) (A := A) :=
  (tilde.functor (CommRingCat.of A)).mapIso (actualEtaleNodeAdjunctionFundamental_smoothIso c).symm.toModuleIso

end UniversalSmoothing
end WP.AlgebraicGeometry
