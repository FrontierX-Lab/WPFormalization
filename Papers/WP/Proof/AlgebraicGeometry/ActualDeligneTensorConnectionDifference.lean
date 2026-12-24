import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernFrameIso

/-! Recover a connection on one tensor factor by subtracting the other connection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Cohomology ContinuousAlternatingMap
open scoped ContDiff Topology

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {M N : OpenComplexLineFrames C}

def untensor (D : OpenComplexLineConnection C (M.tensor N))
    (D' : OpenComplexLineConnection C N) : OpenComplexLineConnection C M where
  localForm i := D.localForm i - D'.localForm i
  smooth i := (D.smooth i).sub (D'.smooth i)
  changeLocal a x hx := by
    let P : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    have hM := (M.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    have hN := (N.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
    have h := D.changeLocal a x hx
    change _ = P _ + complexLineGaugeForm (fun y => M.changeFrame a y * N.changeFrame a y) x at h
    rw [complexLineGaugeForm_mul _ _ (hM.differentiableAt (by simp))
      (hN.differentiableAt (by simp)) (M.nonzero a x hx) (N.nonzero a x hx)] at h
    change D.localForm (C.source a) x - D'.localForm (C.source a) x =
      P (D.localForm (C.target a) (C.arrow a x) - D'.localForm (C.target a) (C.arrow a x)) +
        complexLineGaugeForm (M.changeFrame a) x
    rw [h, D'.changeLocal a x hx, _root_.map_sub]
    change (P _ + (_ + _)) - (P _ + _) = (P _ - P _) + _
    abel

end WP.AlgebraicGeometry.MarkedCurves.Deligne
