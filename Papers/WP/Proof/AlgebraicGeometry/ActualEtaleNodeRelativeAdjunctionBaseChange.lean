import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionOverlap

/-! The grounded native adjunction fundamental map commutes with actual
further étale refinement of an affine node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R C B T : Type) [CommRing R] [CommRing C] [CommRing B] [CommRing T]
    [Algebra R C] [Algebra R B] [Algebra C B] [IsScalarTower R C B]
    [Algebra R T] [Algebra C T] [Algebra B T] [IsScalarTower R C T] [IsScalarTower R B T]
    [Algebra.FormallyEtale R C] [Algebra.Etale B T]

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
private abbrev E (C : Type) [CommRing C] (a : C) := actualUniversalNodeNativeAdjunction C a
local instance etaleNodeRefiningRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

variable (a : C) [Algebra (A C a) B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]
    [Algebra (A C a) T] [IsScalarTower C (A C a) T] [IsScalarTower (A C a) B T] [Algebra.Etale (A C a) T]

/-- On an actual refinement, the scalar extension of the fundamental map
is the original chart's native fundamental map on the refined scheme. -/
theorem actualEtaleNodeGroundFundamentalDifferential_baseChange :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)).toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.lTensor T T (actualEtaleNodeGroundFundamentalDifferential R C B a)) =
    (actualEtaleNodeGroundFundamentalDifferential R C T a).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T).toLinearMap := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let l := (TensorProduct.AlgebraTensorModule.cancelBaseChange (A C a) B T T (E C a)).toLinearMap.comp
    (TensorProduct.AlgebraTensorModule.lTensor T T (actualEtaleNodeGroundFundamentalDifferential R C B a))
  let r := (actualEtaleNodeGroundFundamentalDifferential R C T a).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T).toLinearMap
  let p := actualEtaleNodeGroundDifferentialProjection R C B a
  change l = r
  have h (t : T) :
      (l.restrictScalars B).comp ((TensorProduct.mk B T Ω[B⁄R] t).comp p) =
        (r.restrictScalars B).comp ((TensorProduct.mk B T Ω[B⁄R] t).comp p) := by
    apply (Pi.basisFun B (Fin 2)).ext
    intro i
    let x := actualNodeOrderedCoordinate C a i
    let d := KaehlerDifferential.D R B (algebraMap (A C a) B x)
    change l (t ⊗ₜ[B] p (Pi.basisFun B (Fin 2) i)) = r (t ⊗ₜ[B] p (Pi.basisFun B (Fin 2) i))
    rw [show p (Pi.basisFun B (Fin 2) i) = d from actualEtaleNodeGroundDifferentialProjection_basis R C B a i]
    simp only [l, r, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, d, actualEtaleNodeGroundFundamentalDifferential_D,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply, KaehlerDifferential.mapBaseChange_tmul,
      KaehlerDifferential.map_D, map_smul, ← IsScalarTower.algebraMap_apply (A C a) B T,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  apply LinearMap.restrictScalars_injective B
  apply TensorProduct.ext
  apply LinearMap.ext₂
  intro t z
  obtain ⟨x, rfl⟩ := actualEtaleNodeGroundDifferentialProjection_surjective R C B a z
  exact DFunLike.congr_fun (h t) x

end WP.AlgebraicGeometry.UniversalSmoothing
