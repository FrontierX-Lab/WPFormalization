import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialUniqueness
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeSmoothDescent

/-! Over the original affine ground the actual fundamental differential
detects comparison maps on the genuine nodal adjunction line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open CategoryTheory TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]

variable (c : ActualAffineRelativeNodeChartMaps R C B)

private abbrev u := actualEtaleNodeAdjunctionCechUnit (A := A) c
private theorem diag : affineLineCechDiagonal (u (A := A) c : B ⊗[A] B) = 1 :=
  actualEtaleNodeAdjunctionCechUnit_diag c
private theorem triple : affineLineCech₁₂ (u (A := A) c : B ⊗[A] B) *
    affineLineCech₂₃ (u (A := A) c : B ⊗[A] B) = affineLineCech₁₃ (u (A := A) c : B ⊗[A] B) :=
  actualEtaleNodeAdjunctionCechUnit_cocycle c

variable [Module.FaithfullyFlat A B]

private abbrev L := recoveredAffineLineOfCechUnit (u (A := A) c) (diag c) (triple c)
private abbrev frame := recoveredAffineLineOfCechUnit_linearEquiv (u (A := A) c) (diag c) (triple c)
private abbrev φ : Ω[A⁄R] →ₗ[A] L (A := A) c := actualEtaleNodeAdjunctionFundamental_descended c

/-- Pulling the exact descended differential to the original cover
recovers the literal native frame-coefficient differential. -/
theorem actualEtaleNodeAdjunctionFundamental_coverReadout :
    (frame (A := A) c).toLinearMap.comp (TensorProduct.AlgebraTensorModule.lTensor B B (φ c)) =
      (actualAffineNodeDifferentialFrame c).comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).toLinearMap := by
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  have hOne (ω : Ω[A⁄R]) : frame (A := A) c ((1 : B) ⊗ₜ[A] φ c ω) =
      actualAffineNodeDifferentialFrame c (κ ((1 : B) ⊗ₜ[A] ω)) := by
    rw [recoveredAffineLineOfCechUnit_invariantKernel_one_tmul]
    change ((recoveredAffineLineOfCechUnit_invariantKernel (u (A := A) c) (diag c) (triple c))
      ((recoveredAffineLineOfCechUnit_invariantKernel (u (A := A) c) (diag c) (triple c)).symm
        (actualEtaleNodeAdjunctionFundamental_invariant c ω)) : B) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  apply TensorProduct.AlgebraTensorModule.ext
  intro b ω
  change frame (A := A) c (b ⊗ₜ[A] φ c ω) = (actualAffineNodeDifferentialFrame c).comp κ.toLinearMap (b ⊗ₜ[A] ω)
  rw [show b ⊗ₜ[A] φ c ω = b • ((1 : B) ⊗ₜ[A] φ c ω) by simp [TensorProduct.smul_tmul'],
    show b ⊗ₜ[A] ω = b • ((1 : B) ⊗ₜ[A] ω) by simp [TensorProduct.smul_tmul'], map_smul, map_smul]
  exact congrArg (fun z => b • z) (hOne ω)

/-- Two original affine morphisms to a line framed on the genuine
cover agree if they carry the same relative differential. -/
theorem actualEtaleNodeAdjunctionFundamental_comp_injective
    {M : Type} [AddCommGroup M] [Module A M] (targetFrame : B ≃ₗ[B] B ⊗[A] M) :
    Function.Injective (fun f : L (A := A) c →ₗ[A] M => f.comp (φ c)) := by
  intro f g h
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  let fb := TensorProduct.AlgebraTensorModule.lTensor B B f
  let gb := TensorProduct.AlgebraTensorModule.lTensor B B g
  let μ := TensorProduct.AlgebraTensorModule.lTensor B B (φ (A := A) c)
  let compare := frame (A := A) c
  have hComp : fb.comp μ = gb.comp μ := by
    change f.comp (φ (A := A) c) = g.comp (φ (A := A) c) at h
    rw [← TensorProduct.AlgebraTensorModule.lTensor_comp, ← TensorProduct.AlgebraTensorModule.lTensor_comp]
    exact congrArg (TensorProduct.AlgebraTensorModule.lTensor B B) h
  have hB : fb.comp compare.symm.toLinearMap = gb.comp compare.symm.toLinearMap := by
    apply actualAffineNodeDifferentialFrame_comp_injective c targetFrame
    apply LinearMap.ext
    intro ω
    have hv := DFunLike.congr_fun hComp (κ.symm ω)
    have hFrame := DFunLike.congr_fun (actualEtaleNodeAdjunctionFundamental_coverReadout (A := A) c) (κ.symm ω)
    change compare (μ (κ.symm ω)) = actualAffineNodeDifferentialFrame c (κ (κ.symm ω)) at hFrame
    rw [LinearEquiv.apply_symm_apply] at hFrame
    change fb (compare.symm (actualAffineNodeDifferentialFrame c ω)) =
      gb (compare.symm (actualAffineNodeDifferentialFrame c ω))
    rw [← hFrame, LinearEquiv.symm_apply_apply]
    exact hv
  have hTensor : f.lTensor B = g.lTensor B := by
    apply LinearMap.ext
    intro x
    have hv := DFunLike.congr_fun hB (compare x)
    change fb (compare.symm (compare x)) = gb (compare.symm (compare x)) at hv
    rw [LinearEquiv.symm_apply_apply] at hv
    exact hv
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.zero_iff_lTensor_zero A B (f - g)).mpr
  rw [LinearMap.lTensor_sub, hTensor]
  exact sub_self (LinearMap.lTensor B g)

end WP.AlgebraicGeometry.UniversalSmoothing
