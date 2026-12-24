import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasClassQuotient
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCohomologyClasses
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineTensorProduct

/-! The actual first Chern class in the even cohomology algebra is represented
by the normalized real curvature of the same chart line bundle. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology.OpenComplexLineConnection

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E} {L M : OpenComplexLineFrames C}

private def closedCurvatureRepresentative (D : OpenComplexLineConnection C L) : C.closedForms 2 :=
  ⟨D.curvature, D.differential_curvature⟩

/-- The Chern class in the same closed-form quotient used by the wedge product. -/
def firstChernQuotient (D : OpenComplexLineConnection C L) : C.closedForms 2 ⧸ C.exactForms 2 :=
  (C.exactForms 2).mkQ D.closedCurvatureRepresentative

/-- Independence of connection follows from the actual normalized global difference form. -/
theorem firstChernQuotient_eq (D D' : OpenComplexLineConnection C L) :
    D.firstChernQuotient = D'.firstChernQuotient := by
  apply sub_eq_zero.mp
  change (C.exactForms 2).mkQ D.closedCurvatureRepresentative -
    (C.exactForms 2).mkQ D'.closedCurvatureRepresentative = 0
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ, C.exactForms_succ]
  exact ⟨D.differenceForm D', Subtype.ext (D.differential_differenceForm D')⟩

/-- Tensoring the original chart line frames adds their actual Chern classes. -/
theorem firstChernQuotient_tensor (D : OpenComplexLineConnection C L)
    (D' : OpenComplexLineConnection C M) :
    (D.tensor D').firstChernQuotient = D.firstChernQuotient + D'.firstChernQuotient := by
  have hClosed : (D.tensor D').closedCurvatureRepresentative =
      D.closedCurvatureRepresentative + D'.closedCurvatureRepresentative :=
    Subtype.ext (D.curvature_tensor D')
  change (C.exactForms 2).mkQ (D.tensor D').closedCurvatureRepresentative =
    (C.exactForms 2).mkQ D.closedCurvatureRepresentative +
      (C.exactForms 2).mkQ D'.closedCurvatureRepresentative
  rw [hClosed, map_add]

end WP.Geometry.Cohomology.OpenComplexLineConnection
