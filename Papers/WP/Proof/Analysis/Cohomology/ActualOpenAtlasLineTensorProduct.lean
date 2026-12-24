import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineGaugeCocycle
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineCurvature

/-! The tensor product of actual complex line frame changes takes the sum
of connection forms and the sum of normalized real curvatures. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E}

/-- Genuine tensor product line frames are the products of the original transitions. -/
def OpenComplexLineFrames.tensor (L M : OpenComplexLineFrames C) : OpenComplexLineFrames C where
  changeFrame a x := L.changeFrame a x * M.changeFrame a x
  smooth a := (L.smooth a).mul (M.smooth a)
  nonzero a x hx := mul_ne_zero (L.nonzero a x hx) (M.nonzero a x hx)

namespace OpenComplexLineConnection

variable {L M : OpenComplexLineFrames C}

/-- The original sum of local connections is a connection on the tensor product. -/
def tensor (D : OpenComplexLineConnection C L) (D' : OpenComplexLineConnection C M) :
    OpenComplexLineConnection C (L.tensor M) where
  localForm i := D.localForm i + D'.localForm i
  smooth i := (D.smooth i).add (D'.smooth i)
  changeLocal a x hx := by
    let P : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    have hL := (L.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    have hM := (M.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    change D.localForm (C.source a) x + D'.localForm (C.source a) x =
      P (D.localForm (C.target a) (C.arrow a x) + D'.localForm (C.target a) (C.arrow a x)) +
        complexLineGaugeForm (fun y => L.changeFrame a y * M.changeFrame a y) x
    rw [D.changeLocal a x hx, D'.changeLocal a x hx, _root_.map_add,
      complexLineGaugeForm_mul _ _ (hL.differentiableAt (by simp)) (hM.differentiableAt (by simp))
        (L.nonzero a x hx) (M.nonzero a x hx)]
    change (P _ + _) + (P _ + _) = (P _ + P _) + (_ + _)
    abel

/-- On every original chart the normalized real curvature is additive under tensor product. -/
theorem curvature_tensor (D : OpenComplexLineConnection C L) (D' : OpenComplexLineConnection C M) :
    (D.tensor D').curvature = D.curvature + D'.curvature := by
  apply Subtype.ext
  funext i x
  change (D.tensor D').curvature.val i x = D.curvature.val i x + D'.curvature.val i x
  by_cases hx : x ∈ C.chart i
  · rw [(D.tensor D').curvature_apply i hx, D.curvature_apply i hx, D'.curvature_apply i hx]
    have hD := (D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)
    have hD' := (D'.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)
    let T := ContinuousLinearMap.compContinuousAlternatingMapCLM
      ℝ E ℂ ℝ (Fin 2) realChernCoefficient
    change T (extDeriv (D.localForm i + D'.localForm i) x) =
      T (extDeriv (D.localForm i) x) + T (extDeriv (D'.localForm i) x)
    rw [extDeriv_add (hD.differentiableAt (by simp)) (hD'.differentiableAt (by simp)),
      _root_.map_add]
  · rw [(D.tensor D').curvature.property.2.1 i x hx, D.curvature.property.2.1 i x hx,
      D'.curvature.property.2.1 i x hx, add_zero]

end OpenComplexLineConnection

end WP.Geometry.Cohomology
