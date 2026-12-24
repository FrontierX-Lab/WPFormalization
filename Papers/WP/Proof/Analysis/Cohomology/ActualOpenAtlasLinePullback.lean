import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineCurvature
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasSmoothMap

/-! A map of open chart atlases pulls back the original complex line frames,
their connections and their normalized real curvature. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}
  (P : OpenSmoothChartMap C D)

/-- The original transition scalars pulled back along the given atlas morphism. -/
def pullbackLineFrames (L : OpenComplexLineFrames D) : OpenComplexLineFrames C where
  changeFrame a := L.changeFrame (P.onArrow a) ∘ P.onChart (C.source a)
  smooth a := (L.smooth (P.onArrow a)).comp
    ((P.smooth (C.source a)).mono (C.overlapSub a)) (P.mapsOverlap a)
  nonzero a x hx := L.nonzero (P.onArrow a) (P.onChart (C.source a) x) (P.mapsOverlap a hx)

private theorem derivative_square (a : A) {x : E} (hx : x ∈ C.overlap a) :
    (fderiv ℝ (D.arrow (P.onArrow a)) (P.onChart (C.source a) x)).comp
        (fderiv ℝ (P.onChart (C.source a)) x) =
      (fderiv ℝ (P.onChart (C.target a)) (C.arrow a x)).comp (fderiv ℝ (C.arrow a) x) := by
  have hSource := (P.smooth (C.source a)).contDiffAt
    ((C.chartOpen (C.source a)).mem_nhds (C.overlapSub a hx))
  have hTarget := (P.smooth (C.target a)).contDiffAt
    ((C.chartOpen (C.target a)).mem_nhds (C.mapsTo a hx))
  have hLeft := (D.smooth (P.onArrow a)).contDiffAt
    ((D.overlapOpen (P.onArrow a)).mem_nhds (P.mapsOverlap a hx))
  have hRight := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hEq : D.arrow (P.onArrow a) ∘ P.onChart (C.source a) =ᶠ[𝓝 x]
      P.onChart (C.target a) ∘ C.arrow a := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact P.commutes a y hy
  have hDerivative := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hLeft.differentiableAt (by simp)) (hSource.differentiableAt (by simp)),
    fderiv_comp x (hTarget.differentiableAt (by simp)) (hRight.differentiableAt (by simp))]
    at hDerivative
  exact hDerivative

/-- Pullback of the original connection by the derivatives of the chart morphism. -/
def pullbackLineConnection {L : OpenComplexLineFrames D}
    (connection : OpenComplexLineConnection D L) :
    OpenComplexLineConnection C (P.pullbackLineFrames L) where
  localForm i x :=
    (connection.localForm (P.onIndex i) (P.onChart i x)).compContinuousLinearMap
      (fderiv ℝ (P.onChart i) x)
  smooth i := by
    have hForm := (connection.smooth (P.onIndex i)).comp (P.smooth i) (P.mapsChart i)
    have hDerivative := ((contDiffOn_infty_iff_fderiv_of_isOpen (C.chartOpen i)).mp
      (P.smooth i)).2
    exact contDiffOn_alternating_pullback _ _ hForm hDerivative
  changeLocal a x hx := by
    have hMap := (P.smooth (C.source a)).contDiffAt
      ((C.chartOpen (C.source a)).mem_nhds (C.overlapSub a hx))
    have hFrame := (L.smooth (P.onArrow a)).contDiffAt
      ((D.overlapOpen (P.onArrow a)).mem_nhds (P.mapsOverlap a hx))
    have hLocal :=
      connection.changeLocal (P.onArrow a) (P.onChart (C.source a) x) (P.mapsOverlap a hx)
    rw [P.source_eq, P.target_eq, P.commutes a x hx] at hLocal
    change compContinuousLinearMap
        (connection.localForm (P.onIndex (C.source a)) (P.onChart (C.source a) x))
        (fderiv ℝ (P.onChart (C.source a)) x) =
      compContinuousLinearMap
        (compContinuousLinearMap
          (connection.localForm (P.onIndex (C.target a)) (P.onChart (C.target a) (C.arrow a x)))
          (fderiv ℝ (P.onChart (C.target a)) (C.arrow a x))) (fderiv ℝ (C.arrow a) x) +
      complexLineGaugeForm (L.changeFrame (P.onArrow a) ∘ P.onChart (C.source a)) x
    rw [hLocal, complexLineGaugeForm_pullback _ _ x
      (hMap.differentiableAt (by simp)) (hFrame.differentiableAt (by simp))]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply]
    have hD := congrArg (fun L : E →L[ℝ] F => L ∘ v) (P.derivative_square a hx)
    exact congrArg (fun w : Fin 1 → F =>
      connection.localForm (P.onIndex (C.target a)) (P.onChart (C.target a) (C.arrow a x)) w +
        complexLineGaugeForm (L.changeFrame (P.onArrow a)) (P.onChart (C.source a) x)
          (fderiv ℝ (P.onChart (C.source a)) x ∘ v)) hD

/-- The normalized real curvature of a pulled-back connection is the pullback of its curvature. -/
theorem curvature_pullbackLineConnection {L : OpenComplexLineFrames D}
    (connection : OpenComplexLineConnection D L) :
    (P.pullbackLineConnection connection).curvature = P.pullbackForm connection.curvature := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [(P.pullbackLineConnection connection).curvature_apply i hx, P.pullbackForm_apply _ i hx,
      connection.curvature_apply _ (P.mapsChart i hx)]
    have hMap := (P.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)
    have hMapTwo : ContDiffAt ℝ 2 (P.onChart i) x := hMap.of_le (by simp)
    have hForm := (connection.smooth (P.onIndex i)).contDiffAt
      ((D.chartOpen (P.onIndex i)).mem_nhds (P.mapsChart i hx))
    change realChernCoefficient.compContinuousAlternatingMap
        (extDeriv (fun y => compContinuousLinearMap
          (connection.localForm (P.onIndex i) (P.onChart i y)) (fderiv ℝ (P.onChart i) y)) x) =
      compContinuousLinearMap
        (realChernCoefficient.compContinuousAlternatingMap
          (extDeriv (connection.localForm (P.onIndex i)) (P.onChart i x)))
        (fderiv ℝ (P.onChart i) x)
    have hDerivative := extDeriv_pullback (hForm.differentiableAt (by simp)) hMapTwo (by simp)
    exact (congrArg realChernCoefficient.compContinuousAlternatingMap hDerivative).trans rfl
  · rw [(P.pullbackLineConnection connection).curvature.property.2.1 i x hx,
      (P.pullbackForm connection.curvature).property.2.1 i x hx]

end WP.Geometry.Cohomology.OpenSmoothChartMap
