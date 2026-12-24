import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionCocycle
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionBaseChange

/-! Canonical overlap comparisons restrict along the actual étale maps
from a common affine refinement, as required for the descent cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R C D B T : Type) [CommRing R] [CommRing C] [CommRing D] [CommRing B] [CommRing T]
    [Algebra R C] [Algebra R D] [Algebra R B] [Algebra C B] [Algebra D B]
    [IsScalarTower R C B] [IsScalarTower R D B] [Algebra R T] [Algebra C T] [Algebra D T] [Algebra B T]
    [IsScalarTower R C T] [IsScalarTower R D T] [IsScalarTower R B T]
    [Algebra.FormallyEtale R C] [Algebra.FormallyEtale R D] [Algebra.Etale B T]

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
private abbrev E (C : Type) [CommRing C] (a : C) := actualUniversalNodeNativeAdjunction C a
local instance etaleNodeComparisonRefiningRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

variable (a : C) (b : D)
    [Algebra (A C a) B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]
    [Algebra (A C a) T] [IsScalarTower C (A C a) T] [IsScalarTower (A C a) B T] [Algebra.Etale (A C a) T]
    [Algebra (A D b) B] [IsScalarTower D (A D b) B] [Algebra.Etale (A D b) B]
    [Algebra (A D b) T] [IsScalarTower D (A D b) T] [IsScalarTower (A D b) B T] [Algebra.Etale (A D b) T]

/-- Restricting the actual affine overlap transition gives the canonical
transition of the same two node charts on the actual refined ring. -/
theorem actualEtaleNodeGroundAdjunctionComparison_baseChange :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
        (actualEtaleNodeGroundAdjunctionComparison R C D B a b) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange (A D b) B T T (E D b) =
        actualEtaleNodeGroundAdjunctionComparison R C D T a b := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let e := actualEtaleNodeGroundAdjunctionComparison R C D B a b
  let α := TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)
  let β := TensorProduct.AlgebraTensorModule.cancelBaseChange (A D b) B T T (E D b)
  let η := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T
  let f := actualEtaleNodeGroundFundamentalDifferential R C B a
  let g := actualEtaleNodeGroundFundamentalDifferential R D B b
  let f' := actualEtaleNodeGroundFundamentalDifferential R C T a
  let g' := actualEtaleNodeGroundFundamentalDifferential R D T b
  apply actualEtaleNodeGroundAdjunctionComparison_eq R C D T a b
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := η.surjective x
  let F := TensorProduct.AlgebraTensorModule.lTensor T T f
  let G := TensorProduct.AlgebraTensorModule.lTensor T T g
  let h := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e
  change β (h (α.symm (f' (η z)))) = g' (η z)
  have hk := DFunLike.congr_fun
    (actualEtaleNodeGroundFundamentalDifferential_baseChange R C B T a) z
  have hl := DFunLike.congr_fun
    (actualEtaleNodeGroundFundamentalDifferential_baseChange R D B T b) z
  change α (F z) = f' (η z) at hk
  change β (G z) = g' (η z) at hl
  rw [← hk, LinearEquiv.symm_apply_apply, ← hl]
  apply congrArg β
  have hr : e.toLinearMap.comp f = g := actualEtaleNodeGroundAdjunctionComparison_fundamental R C D B a b
  have hh := congrArg (TensorProduct.AlgebraTensorModule.lTensor T T) hr
  rw [TensorProduct.AlgebraTensorModule.lTensor_comp] at hh
  exact DFunLike.congr_fun hh z

end WP.AlgebraicGeometry.UniversalSmoothing
