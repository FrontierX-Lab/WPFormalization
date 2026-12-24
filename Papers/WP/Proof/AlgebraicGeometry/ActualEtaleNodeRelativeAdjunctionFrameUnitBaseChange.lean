import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionFrameUnits

/-! The actual affine transition unit restricts by the original coefficient
map on every further étale refinement of the overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
private abbrev E (C : Type) [CommRing C] (a : C) := actualUniversalNodeNativeAdjunction C a
local instance etaleNodeFrameUnitRefiningRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

section OneFrame

variable (C B T : Type) [CommRing C] [CommRing B] [CommRing T] (a : C)
  [Algebra (A C a) B] [Algebra (A C a) T] [Algebra B T] [IsScalarTower (A C a) B T]

/-- The actual native frame restricts through the literal tensor comparison. -/
theorem actualEtaleNodeAdjunctionFrame_cancelBaseChange (x : B) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)
      ((1 : T) ⊗ₜ[B] actualEtaleNodeAdjunctionFrame C a B x) =
      actualEtaleNodeAdjunctionFrame C a T (algebraMap B T x) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  simp only [actualEtaleNodeAdjunctionFrame, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.rid_symm_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    Algebra.smul_def, mul_one]

end OneFrame

variable (R C D B T : Type) [CommRing R] [CommRing C] [CommRing D] [CommRing B] [CommRing T]
    [Algebra R C] [Algebra R D] [Algebra R B] [Algebra C B] [Algebra D B]
    [IsScalarTower R C B] [IsScalarTower R D B] [Algebra R T] [Algebra C T] [Algebra D T] [Algebra B T]
    [IsScalarTower R C T] [IsScalarTower R D T] [IsScalarTower R B T]
    [Algebra.FormallyEtale R C] [Algebra.FormallyEtale R D] [Algebra.Etale B T]
variable (a : C) (b : D)
    [Algebra (A C a) B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]
    [Algebra (A C a) T] [IsScalarTower C (A C a) T] [IsScalarTower (A C a) B T] [Algebra.Etale (A C a) T]
    [Algebra (A D b) B] [IsScalarTower D (A D b) B] [Algebra.Etale (A D b) B]
    [Algebra (A D b) T] [IsScalarTower D (A D b) T] [IsScalarTower (A D b) B T] [Algebra.Etale (A D b) T]

/-- The actual transition unit on a common affine chart is read unchanged
by the original algebra map to a further étale refinement. -/
theorem actualEtaleNodeGroundAdjunctionFrameUnit_baseChange :
    Units.map (algebraMap B T).toMonoidHom (actualEtaleNodeGroundAdjunctionFrameUnit R C D B a b) =
      actualEtaleNodeGroundAdjunctionFrameUnit R C D T a b := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let leftB := actualEtaleNodeAdjunctionFrame C a B
  let leftT := actualEtaleNodeAdjunctionFrame C a T
  let rightB := actualEtaleNodeAdjunctionFrame D b B
  let rightT := actualEtaleNodeAdjunctionFrame D b T
  let eB := actualEtaleNodeGroundAdjunctionComparison R C D B a b
  let eT := actualEtaleNodeGroundAdjunctionComparison R C D T a b
  let α := TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)
  let β := TensorProduct.AlgebraTensorModule.cancelBaseChange (A D b) B T T (E D b)
  let u := actualEtaleNodeGroundAdjunctionFrameUnit R C D B a b
  let u' := actualEtaleNodeGroundAdjunctionFrameUnit R C D T a b
  have h := DFunLike.congr_fun (actualEtaleNodeGroundAdjunctionComparison_baseChange R C D B T a b) (leftT 1)
  change β (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) eB (α.symm (leftT 1))) = eT (leftT 1) at h
  have hα : α ((1 : T) ⊗ₜ[B] leftB 1) = leftT 1 := by
    simpa only [map_one] using actualEtaleNodeAdjunctionFrame_cancelBaseChange C B T a 1
  have hβ : β ((1 : T) ⊗ₜ[B] rightB (u : B)) = rightT (algebraMap B T u) :=
    actualEtaleNodeAdjunctionFrame_cancelBaseChange D B T b u
  nth_rewrite 1 [← hα] at h
  rw [LinearEquiv.symm_apply_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply] at h
  have hB : eB (leftB 1) = rightB (u : B) := by
    simpa only [mul_one] using actualEtaleNodeGroundAdjunctionFrameUnit_readout R C D B a b 1
  have hT : eT (leftT 1) = rightT (u' : T) := by
    simpa only [mul_one] using actualEtaleNodeGroundAdjunctionFrameUnit_readout R C D T a b 1
  rw [hB, hβ, hT] at h
  exact Units.ext (rightT.injective h)

end WP.AlgebraicGeometry.UniversalSmoothing
