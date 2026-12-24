import Papers.WP.Proof.Analysis.Cohomology.ActualRingPairing
import Papers.WP.Proof.Topology.Clutching.MarkedCotangentClutchingIntegral

/-! The normalized curvature of each actual marked cotangent line gives
a real class on the same compactified four-point base. Its pairing uses
the actual global de Rham cup ring and the original orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.MarkedFubiniStudy

open MeasureTheory
open ProjectiveNodal ProjectiveDeRham ProjectiveWedge ProjectiveStokes
open ProjectiveRealCohomology ProjectiveCohomologyComputation MarkedClutching

/-- Reconstruct the marked connection's normalized chart tensor from its
measured coefficient on the oriented real basis `(1, I)`. -/
def actualFourMarkedChernChart (a : Fin 4) (i : Bool) (z : ℂ) :
    ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.I / (2 * Real.pi) * markedCurvatureCoefficient a i z) • planeAreaForm

theorem actualFourMarkedChernChart_eq (a : Fin 4) (i : Bool) (z : ℂ) :
    actualFourMarkedChernChart a i z = (normalizedCurvatureForm.val i).val z := by
  apply twoForm_ext_basis
  rw [actualFourMarkedChernChart, ContinuousAlternatingMap.smul_apply,
    planeAreaForm_basis, smul_eq_mul, mul_one, markedCurvatureCoefficient_normalized,
    normalizedCurvatureForm_basis]

private def actualFourMarkedSmoothChart (a : Fin 4) (i : Bool) :
    SmoothForms.smoothForms ℂ ℂ 2 :=
  ⟨actualFourMarkedChernChart a i, by
    have h : actualFourMarkedChernChart a i = (normalizedCurvatureForm.val i).val :=
      funext (actualFourMarkedChernChart_eq a i)
    rw [h]
    exact SmoothForms.smooth ℂ ℂ (normalizedCurvatureForm.val i)⟩

/-- The two tensors constructed from the original marked line glue along
the existing compactified four-point chart transition. -/
def actualFourMarkedChernForm (a : Fin 4) : atlasForms 2 :=
  ⟨actualFourMarkedSmoothChart a, by
    intro i j z hz
    change actualFourMarkedChernChart a i z =
      transitionPullback 2 i j (actualFourMarkedChernChart a j) z
    rw [actualFourMarkedChernChart_eq a i z, funext (actualFourMarkedChernChart_eq a j)]
    exact compatible normalizedCurvatureForm i j z hz⟩

theorem actualFourMarkedChernForm_changeCharts (a : Fin 4) (i j : Bool) (z : ℂ)
    (hz : z ∈ ((lineChart i).symm.trans (lineChart j)).source) :
    actualFourMarkedChernChart a i z =
      ContinuousAlternatingMap.compContinuousLinearMap
        (actualFourMarkedChernChart a j (((lineChart i).symm.trans (lineChart j)) z))
        (fderiv ℝ ((lineChart i).symm.trans (lineChart j)) z) :=
  compatible_actual_charts (actualFourMarkedChernForm a) i j z hz

theorem actualFourMarkedChernForm_eq (a : Fin 4) :
    actualFourMarkedChernForm a = normalizedCurvatureForm := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact funext (actualFourMarkedChernChart_eq a i)

private theorem actualFourMarkedChernForm_real (a : Fin 4) :
    conjugateForm 2 (actualFourMarkedChernForm a) = actualFourMarkedChernForm a := by
  rw [actualFourMarkedChernForm_eq]
  exact normalizedCurvatureForm_real

/-- The real cycle of the actual marked cotangent curvature, represented
by its chart tensors and with only a degree-two component. -/
def actualFourMarkedPsiCycle (a : Fin 4) : realProjectiveDGA.evenCycles :=
  ⟨⟨(0, 0, actualFourMarkedChernForm a), by
    change (conjugateForm 0 0, conjugateForm 1 0, conjugateForm 2 (actualFourMarkedChernForm a)) =
      (0, 0, actualFourMarkedChernForm a)
    rw [map_zero, map_zero, actualFourMarkedChernForm_real]⟩, by
    constructor
    · apply Subtype.ext
      change (0, atlasDifferential 0 0, atlasDifferential 1 0) = (0, 0, 0)
      simp only [map_zero]
    · apply Subtype.ext
      change (0, -(0 : atlasForms 1), actualFourMarkedChernForm a) =
        (0, 0, actualFourMarkedChernForm a)
      rw [neg_zero]⟩

theorem actualFourMarkedPsiCycle_eq (a : Fin 4) :
    actualFourMarkedPsiCycle a = realCurvatureCycle := by
  apply Subtype.ext
  apply Subtype.ext
  change (0, 0, actualFourMarkedChernForm a) = (0, 0, normalizedCurvatureForm)
  rw [actualFourMarkedChernForm_eq]

/-- The class of the original marked cotangent connection in the genuine
real de Rham cup ring of the four-point base. -/
def actualFourMarkedPsiClass (a : Fin 4) : RealProjectiveCohomology :=
  realProjectiveDGA.evenToTotal (realProjectiveDGA.evenClassMap (actualFourMarkedPsiCycle a))

theorem actualFourMarkedPsi_pairing (a : Fin 4) :
    realTotalPairing (actualFourMarkedPsiClass a) = 1 := by
  rw [actualFourMarkedPsiClass, actualFourMarkedPsiCycle_eq]
  exact realTotalPairing_curvature

theorem actualFourMarkedPsi_pairing_eq_chart_integral (a : Fin 4) (i : Bool) :
    realTotalPairing (actualFourMarkedPsiClass a) =
      ∫ z : ℂ, (Complex.I / (2 * Real.pi) * markedCurvatureCoefficient a i z).re := by
  rw [actualFourMarkedPsi_pairing, markedCurvatureCoefficient_integral]

theorem actualFourMarkedPsi_pairing_eq_winding (a : Fin 4) (i : Bool) :
    realTotalPairing (actualFourMarkedPsiClass a) =
      (WP.CircleLift.winding (frameLoop a) : ℝ) := by
  rw [actualFourMarkedPsi_pairing_eq_chart_integral a i]
  exact marked_curvature_integral_eq_clutching_winding a i

end WP.Geometry.MarkedFubiniStudy
