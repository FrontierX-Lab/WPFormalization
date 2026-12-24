import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicCommonFiniteChart

/-! The original marked parameter maps in the common affine coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial
open WP.Geometry.OriginalMarkedCartier WP.Geometry.SmoothParameterChanges
open WP.Geometry.ActualMarkedCoordinates

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {D : Type} [CommRing D] (φ : BaseRing K →+* D)

/-- The unchanged original ground field maps agree in every parameter chart. -/
theorem markedLogCommon_ground (i : Fin 3) (a : K) :
    markedRingMap K i (algebraMap K (markedBaseRing K) a) = coefficientMap K a := by
  have h := RingHom.congr_fun (markedRingMap_comp K i) (C a)
  change markedRingMap K i (algebraMap (Polynomial K) (markedBaseRing K) (C a)) = _ at h
  rw [specialization_C] at h
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (markedBaseRing K)]
  exact h

/-- The original collision-regularized parameter specializes to the three
ordered values used by the true gluing. -/
theorem markedLogCommon_parameter (i : Fin 3) :
    markedRingMap K i (markedParameter K) = parameterValue K i := by
  have h := RingHom.congr_fun (markedRingMap_comp K i) X
  change markedRingMap K i (markedParameter K) = _ at h
  exact h.trans (specialization_X K i)

/-- The fixed common parameter as a genuine unit in the test ring. -/
def markedLogCommonParameterUnit : Dˣ :=
  Units.map φ.toMonoidHom (SmoothBaseP1.parameterUnit K)

/-- Its complement is a genuine unit from the original reflected parameter chart. -/
def markedLogCommonComplementUnit : Dˣ :=
  Units.map φ.toMonoidHom (parameterUnit K 2)

theorem markedLogCommonComplementUnit_val :
    (markedLogCommonComplementUnit K φ).val = 1 - (markedLogCommonParameterUnit K φ).val := by
  have h₁ : (SmoothBaseP1.parameterUnit K).val = SmoothBaseP1.parameter K :=
    SmoothBaseP1.parameterUnit_val K
  have h₂ : (parameterUnit K 2).val = 1 - SmoothBaseP1.parameter K := parameterUnit_coe K 2
  change φ (parameterUnit K 2).val = 1 - φ (SmoothBaseP1.parameterUnit K).val
  rw [h₁, h₂, map_sub, map_one]

theorem markedLogCommonMappedParameter (i : Fin 3) :
    let t := markedLogCommonParameterUnit K φ
    let w := markedLogCommonComplementUnit K φ
    (φ.comp (markedRingMap K i)) (markedParameter K) = ![t.val, (t⁻¹).val, w.val] i := by
  have h₁ : (SmoothBaseP1.parameterUnit K).val = SmoothBaseP1.parameter K :=
    SmoothBaseP1.parameterUnit_val K
  have h₂ : (parameterUnit K 2).val = 1 - SmoothBaseP1.parameter K := parameterUnit_coe K 2
  rw [RingHom.comp_apply, markedLogCommon_parameter]
  fin_cases i
  · exact congrArg φ h₁.symm
  · rfl
  · exact congrArg φ h₂.symm

theorem markedLogCommonFiniteCoordinate_units (u : D) (i : Fin 3) :
    let t := markedLogCommonParameterUnit K φ
    let w := markedLogCommonComplementUnit K φ
    markedLogCommonFiniteCoordinate K φ u i =
      ![u * (t⁻¹).val, u, (1 - u) * (w⁻¹).val] i := by
  fin_cases i
  · exact mul_comm _ _
  · rfl
  · exact mul_comm _ _

end WP.Geometry.GlobalConormal
