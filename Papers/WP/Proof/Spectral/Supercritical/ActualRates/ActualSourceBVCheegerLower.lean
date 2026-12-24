import Papers.WP.Proof.Spectral.Supercritical.ActualRates.ConditionalCheegerEndpoints
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.EmptyCutCheegerComparison
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualUncutBVLower

/-! The original BV lower estimate uses the same source lift and the
same common-boundary numerator and areas as the spectral observables. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.SupercriticalActualRates

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.EndpointWaists WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.PruningCapScoreComparison
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Spectral.RelativeGeodesic
open scoped ENNReal UpperHalfPlane MatrixGroups

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}

/-- The original real-valued BV lower comparison on every stable source
surface, using its exact native uncut quotient and geometric infimum. -/
theorem sourceBVCheegerLowerComparison_actual (W : ClassicalWPSource B) :
    SourceBVCheegerLowerComparison W := by
  intro g n hs X
  let h := (commonBoundaryCheegerInf A X).toReal
  change 0 < h → h / (1 + h) ≤ (sourceActualBVCheeger W g n X).toReal
  intro hh
  let l := sourceLift W g n hs X
  let hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
  let z : ℍ := ⟨Complex.I, by simp⟩
  have hFinCommon : commonBoundaryCheegerInf A X ≠ ⊤ := by
    intro htop
    exact hh.ne' (by simp [h, htop])
  have hz : z ∈ cutOpen l.group ∅ := by simp [cutOpen, upstairsCut, cutTrace]
  have hNative : commonBoundaryCheegerInf A X ≤ nativeUncutInternalInfimum l.group hf z :=
    WP.V5.EndpointCuts.commonBoundaryCheegerInf_le_nativeInternalInfimum_emptyCut
      A X (hc g n X) l z hz
  have hThreshold : ENNReal.ofReal h ≤ nativeUncutInternalInfimum l.group hf z :=
    (ENNReal.ofReal_toReal hFinCommon).le.trans hNative
  have hBV := actualUncut_bv_cheeger_lower_of_threshold l.group hf z hh hThreshold
  have hFinBV : Cheeger.actualBVCheeger l.group ≠ ⊤ :=
    ne_top_of_le_ne_top hFinCommon
      (WP.V5.Stage1.DenseCheeger.actualBVCheeger_le_commonBoundaryCheegerInf A hc X l)
  rw [sourceActualBVCheeger, dite_eq_left hs]
  have hResult := ENNReal.toReal_mono hFinBV hBV
  have hCoeff : 0 ≤ h / (1 + h) := div_nonneg hh.le (by positivity)
  rwa [ENNReal.toReal_ofReal hCoeff] at hResult

end WP.V5.Stage1.SupercriticalActualRates
