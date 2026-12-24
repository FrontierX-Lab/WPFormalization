import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLinePullback
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientChernClass
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientPullback

/-! The actual real Chern class is natural for maps of the original chart atlases. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenSmoothChartMap

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}
  (P : OpenSmoothChartMap C D)

/-- Taking the normalized real Chern class commutes with chart pullback. -/
theorem firstChernQuotient_pullback {L : OpenComplexLineFrames D}
    (connection : OpenComplexLineConnection D L) :
    P.pullbackQuotient 2 connection.firstChernQuotient =
      (P.pullbackLineConnection connection).firstChernQuotient := by
  change P.pullbackQuotient 2
      ((D.exactForms 2).mkQ ⟨connection.curvature, connection.differential_curvature⟩) =
    (C.exactForms 2).mkQ
      ⟨(P.pullbackLineConnection connection).curvature,
        (P.pullbackLineConnection connection).differential_curvature⟩
  rw [P.pullbackQuotient_mk]
  apply congrArg (C.exactForms 2).mkQ
  apply Subtype.ext
  exact (P.curvature_pullbackLineConnection connection).symm

end WP.Geometry.Cohomology.OpenSmoothChartMap
