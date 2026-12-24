import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionComparisonBaseChange

/-! The canonical transition of literal affine node charts as a unit in
its two native frames, with exact cocycle and refinement laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {B : Type} [CommRing B]

private theorem affineLineAut_apply (e : B ≃ₗ[B] B) (x : B) : e x = x * e 1 := by
  rw [show e x = e (x • 1) by simp [smul_eq_mul], map_smul, smul_eq_mul]

private def affineLineAutUnit (e : B ≃ₗ[B] B) : Bˣ where
  val := e 1
  inv := e.symm 1
  val_inv := by rw [mul_comm, ← affineLineAut_apply e, LinearEquiv.apply_symm_apply]
  inv_val := by rw [mul_comm, ← affineLineAut_apply e.symm, LinearEquiv.symm_apply_apply]

variable (R C D B : Type) [CommRing R] [CommRing C] [CommRing D] [CommRing B]
    [Algebra R C] [Algebra R D] [Algebra C B] [Algebra D B] [Algebra R B]
    [IsScalarTower R C B] [IsScalarTower R D B] [Algebra.FormallyEtale R C] [Algebra.FormallyEtale R D]

private abbrev A (S : Type) [CommRing S] (a : S) := NodeTensor.CoordinateRing S a
private abbrev E (S : Type) [CommRing S] (a : S) := actualUniversalNodeNativeAdjunction S a
local instance etaleNodeUnitRing (S : Type) [CommRing S] (a : S) : CommRing (A S a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing S a))

variable (a : C) (b : D) [Algebra (A C a) B] [Algebra (A D b) B]
  [IsScalarTower C (A C a) B] [IsScalarTower D (A D b) B] [Algebra.Etale (A C a) B] [Algebra.Etale (A D b) B]

/-- The transition unit of the two native frames on the actual overlap. -/
def actualEtaleNodeGroundAdjunctionFrameUnit : Bˣ := by
  letI := actualUniversalNodeNativeAdjunctionModule C a
  letI := actualUniversalNodeNativeAdjunctionModule D b
  exact affineLineAutUnit (actualEtaleNodeAdjunctionFrame C a B ≪≫ₗ
    actualEtaleNodeGroundAdjunctionComparison R C D B a b ≪≫ₗ (actualEtaleNodeAdjunctionFrame D b B).symm)

/-- Multiplication by the extracted unit is the actual canonical
comparison in the two native frames. -/
theorem actualEtaleNodeGroundAdjunctionFrameUnit_readout (x : B) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    actualEtaleNodeGroundAdjunctionComparison R C D B a b (actualEtaleNodeAdjunctionFrame C a B x) =
      actualEtaleNodeAdjunctionFrame D b B ((actualEtaleNodeGroundAdjunctionFrameUnit R C D B a b : B) * x) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let left := actualEtaleNodeAdjunctionFrame C a B
  let right := actualEtaleNodeAdjunctionFrame D b B
  let e := actualEtaleNodeGroundAdjunctionComparison R C D B a b
  let l := left ≪≫ₗ e ≪≫ₗ right.symm
  have h := affineLineAut_apply l x
  apply right.symm.injective
  change l x = right.symm (right (l 1 * x))
  rw [LinearEquiv.symm_apply_apply, h, mul_comm]

variable (H : Type) [CommRing H] [Algebra R H] [Algebra H B] [IsScalarTower R H B]
  [Algebra.FormallyEtale R H] (c : H) [Algebra (A H c) B] [IsScalarTower H (A H c) B] [Algebra.Etale (A H c) B]

/-- The actual frame units obey the multiplicative law in the order
used by the affine Čech coaction. -/
theorem actualEtaleNodeGroundAdjunctionFrameUnit_cocycle :
    actualEtaleNodeGroundAdjunctionFrameUnit R C H B a c =
      actualEtaleNodeGroundAdjunctionFrameUnit R C D B a b *
        actualEtaleNodeGroundAdjunctionFrameUnit R D H B b c := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let := actualUniversalNodeNativeAdjunctionModule H c
  apply Units.ext
  let s := actualEtaleNodeGroundAdjunctionFrameUnit R C D B a b
  let t := actualEtaleNodeGroundAdjunctionFrameUnit R D H B b c
  let h := actualEtaleNodeGroundAdjunctionComparison_cocycle R C D B a b H c
  have hz := DFunLike.congr_fun h (actualEtaleNodeAdjunctionFrame C a B 1)
  change actualEtaleNodeGroundAdjunctionComparison R D H B b c
    (actualEtaleNodeGroundAdjunctionComparison R C D B a b (actualEtaleNodeAdjunctionFrame C a B 1)) =
      actualEtaleNodeGroundAdjunctionComparison R C H B a c (actualEtaleNodeAdjunctionFrame C a B 1) at hz
  rw [actualEtaleNodeGroundAdjunctionFrameUnit_readout, mul_one,
    actualEtaleNodeGroundAdjunctionFrameUnit_readout, actualEtaleNodeGroundAdjunctionFrameUnit_readout, mul_one] at hz
  rw [Units.val_mul, mul_comm]
  exact (actualEtaleNodeAdjunctionFrame H c B).injective hz.symm

end WP.AlgebraicGeometry.UniversalSmoothing
