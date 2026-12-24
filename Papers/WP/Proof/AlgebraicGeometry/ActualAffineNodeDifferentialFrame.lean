import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartReadout

/-! Read the actual relative fundamental differential in the original
ordered frame, with its literal chart comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open Algebra TensorProduct KaehlerDifferential
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R C D B : Type} [CommRing R] [CommRing C] [CommRing D] [CommRing B] [Algebra R B]

private abbrev N (E : Type) [CommRing E] (a : E) := NodeTensor.CoordinateRing E a
local instance affineNodeDifferentialRing (E : Type) [CommRing E] (a : E) : CommRing (N E a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing E a))

private abbrev coefficientMap (c : ActualAffineRelativeNodeChartMaps R C B) : C →+* B :=
  c.coordinate.comp (algebraMap C (N C c.smoothing))

/-- The coefficients of the actual differential in the native ordered frame. -/
def actualAffineNodeDifferentialFrame (c : ActualAffineRelativeNodeChartMaps R C B) :
    Ω[B⁄R] →ₗ[B] B := by
  letI : Algebra R C := c.coefficient.toAlgebra
  letI : Algebra (N C c.smoothing) B := c.coordinate.toAlgebra
  letI : Algebra C B := (coefficientMap c).toAlgebra
  letI : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  letI : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  letI := c.coefficient_etale.toAlgebra
  letI := c.coordinate_etale.toAlgebra
  letI := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  exact (actualEtaleNodeAdjunctionFrame C c.smoothing B).symm.toLinearMap.comp
    (actualEtaleNodeGroundFundamentalDifferential R C B c.smoothing)

/-- The actual comparison of ordered frames transports the differential
by precisely the corresponding overlap unit. -/
theorem actualAffineNodeDifferentialFrame_changeFrame
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D B)
    (ω : Ω[B⁄R]) :
    actualAffineNodeDifferentialFrame r ω =
      (l.frameUnit r : B) * actualAffineNodeDifferentialFrame l ω := by
  let := l.coefficient.toAlgebra
  let := r.coefficient.toAlgebra
  let := l.coordinate.toAlgebra
  let := r.coordinate.toAlgebra
  let := (coefficientMap l).toAlgebra
  let := (coefficientMap r).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' l.ground_eq.symm
  let : IsScalarTower R D B := IsScalarTower.of_algebraMap_eq' r.ground_eq.symm
  let : IsScalarTower C (N C l.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower D (N D r.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := l.coefficient_etale.toAlgebra
  let := r.coefficient_etale.toAlgebra
  let := l.coordinate_etale.toAlgebra
  let := r.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C l.smoothing
  let := actualUniversalNodeNativeAdjunctionModule D r.smoothing
  let frameL := actualEtaleNodeAdjunctionFrame C l.smoothing B
  let frameR := actualEtaleNodeAdjunctionFrame D r.smoothing B
  let dL := actualEtaleNodeGroundFundamentalDifferential R C B l.smoothing
  let dR := actualEtaleNodeGroundFundamentalDifferential R D B r.smoothing
  let compare := actualEtaleNodeGroundAdjunctionComparison R C D B l.smoothing r.smoothing
  have hCompare : compare (dL ω) = dR ω := DFunLike.congr_fun
    (actualEtaleNodeGroundAdjunctionComparison_fundamental R C D B l.smoothing r.smoothing) ω
  have hFrame := actualEtaleNodeGroundAdjunctionFrameUnit_readout R C D B l.smoothing r.smoothing
    (frameL.symm (dL ω))
  change compare (frameL (frameL.symm (dL ω))) = frameR ((l.frameUnit r : B) * frameL.symm (dL ω)) at hFrame
  rw [LinearEquiv.apply_symm_apply, hCompare] at hFrame
  apply frameR.injective
  change frameR (frameR.symm (dR ω)) = frameR ((l.frameUnit r : B) * frameL.symm (dL ω))
  rw [LinearEquiv.apply_symm_apply]
  exact hFrame

/-- The coefficient of the actual differential of a function restricts
through the original étale scalar map. -/
theorem actualAffineNodeDifferentialFrame_refine_D
    {T : Type} [CommRing T] [Algebra R T]
    (c : ActualAffineRelativeNodeChartMaps R C B) (ρ : B →ₐ[R] T) (hρ : ρ.toRingHom.Etale) (b : B) :
    actualAffineNodeDifferentialFrame (c.refine ρ hρ) (KaehlerDifferential.D R T (ρ b)) =
      ρ (actualAffineNodeDifferentialFrame c (KaehlerDifferential.D R B b)) := by
  let d := c.refine ρ hρ
  let := c.coefficient.toAlgebra
  let := c.coordinate.toAlgebra
  let := (coefficientMap c).toAlgebra
  let : Algebra (N C c.smoothing) T := d.coordinate.toAlgebra
  let : Algebra C T := (coefficientMap d).toAlgebra
  let := ρ.toRingHom.toAlgebra
  let : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' ρ.comp_algebraMap.symm
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower R C T := IsScalarTower.of_algebraMap_eq' d.ground_eq.symm
  let : IsScalarTower C (N C c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C (N C c.smoothing) T := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (N C c.smoothing) B T := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let : Algebra.Etale (N C c.smoothing) T := d.coordinate_etale.toAlgebra
  let := hρ.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  let E := actualUniversalNodeNativeAdjunction C c.smoothing
  let α := TensorProduct.AlgebraTensorModule.cancelBaseChange (N C c.smoothing) B T T E
  let frameB := actualEtaleNodeAdjunctionFrame C c.smoothing B
  let frameT := actualEtaleNodeAdjunctionFrame C c.smoothing T
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T
  let μ := actualEtaleNodeGroundFundamentalDifferential R C B c.smoothing
  let μ' := actualEtaleNodeGroundFundamentalDifferential R C T c.smoothing
  have hκ : κ ((1 : T) ⊗ₜ[B] KaehlerDifferential.D R B b) = KaehlerDifferential.D R T (ρ b) := by
    apply κ.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R B T b).symm
  have h := DFunLike.congr_fun (actualEtaleNodeGroundFundamentalDifferential_baseChange R C B T c.smoothing)
    ((1 : T) ⊗ₜ[B] KaehlerDifferential.D R B b)
  change α ((1 : T) ⊗ₜ[B] μ (KaehlerDifferential.D R B b)) = μ' (κ ((1 : T) ⊗ₜ[B] KaehlerDifferential.D R B b)) at h
  rw [hκ] at h
  have hFrame := actualEtaleNodeAdjunctionFrame_cancelBaseChange C B T c.smoothing (frameB.symm (μ (KaehlerDifferential.D R B b)))
  change α ((1 : T) ⊗ₜ[B] frameB (frameB.symm (μ (KaehlerDifferential.D R B b)))) =
    frameT (ρ (frameB.symm (μ (KaehlerDifferential.D R B b)))) at hFrame
  rw [LinearEquiv.apply_symm_apply] at hFrame
  apply frameT.injective
  change frameT (frameT.symm (μ' (KaehlerDifferential.D R T (ρ b)))) = frameT (ρ (frameB.symm (μ (KaehlerDifferential.D R B b))))
  rw [LinearEquiv.apply_symm_apply, ← h]
  exact hFrame

end WP.AlgebraicGeometry.UniversalSmoothing
