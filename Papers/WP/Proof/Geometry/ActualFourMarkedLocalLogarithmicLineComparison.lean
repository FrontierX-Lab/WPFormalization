import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlanePositive
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjPermutation
import Papers.WP.Proof.Geometry.ActualGradedProjectivePositiveCoverComparison
import Papers.WP.Proof.Geometry.ActualGradedProjectivePositivePullback
import Papers.WP.Proof.Geometry.OriginalMarkedLogExtIsomorphism
import Batteries.Tactic.OpenPrivate

/-! The fixed positive-plane line pulls back to the actual original marked
log Ext line on each of the three conic models. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ProjectiveConicO1
open WP.Geometry.OriginalExtAmbientTwist WP.Geometry.OriginalMarkedLogExt
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing

namespace WP.Geometry.GlobalConormal

open private changedGrading changedProjection markedProjVariable markedProjLogGradedMap_relevant
  from Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjCoordinates
open private markedLogPlaneRenaming markedLogPlaneRenaming_surjective markedLogPlaneRenaming_X
  from Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjPermutation
open private scalarExtendedIrrelevant_le_map in gradedProjScalarChange

variable (K : Type) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev targetGrade := MvPolynomial.homogeneousSubmodule (Fin 3) K

private abbrev sourceMap (i : Fin 3) : targetGrade K →+*ᵍ changedGrading K :=
  (markedProjLogGradedMap K).comp (markedLogPlaneRenaming K i)

private theorem sourceMap_relevant (i : Fin 3) : HomogeneousIdeal.irrelevant (changedGrading K) ≤
    (HomogeneousIdeal.irrelevant (targetGrade K)).map (sourceMap K i) :=
  HomogeneousIdeal.irrelevant_le_map_comp
    (SurjectiveGradedProj.relevant _ (markedLogPlaneRenaming_surjective K i))
    (markedProjLogGradedMap_relevant K)

private abbrev localProjMap (i : Fin 3) := Proj.map (sourceMap K i) (sourceMap_relevant K i)

private theorem actualMarkedLogarithmicLocalMap_factor (i : Fin 3) :
    actualMarkedLogarithmicLocalMap K i =
      (actualMarkedLogarithmicProjIso K).hom ≫ localProjMap K i := by
  unfold actualMarkedLogarithmicLocalMap actualMarkedLogarithmicPlaneMap markedLogPlanePermute
  rw [Category.assoc, ← Proj.map_comp]

private abbrev shiftedScalarMap : ProjectiveSmoothing.grading K →+*ᵍ changedGrading K :=
  gradedProjScalarMap (S := markedBaseRing K) (ProjectiveSmoothing.grading K)

private abbrev localCoords (i j : Fin 3) := sourceMap K i (MvPolynomial.X j)

private theorem localCoords_X (i j : Fin 3) :
    localCoords K i j = markedProjLogCoordinate K (markedLogCoordinatePermutation i j) := by
  change markedProjLogGradedMap K (markedLogPlaneRenaming K i (MvPolynomial.X j)) = _
  rw [markedLogPlaneRenaming_X, markedProjLogGradedMap_X]

private abbrev varDegree (i : Fin 3) : markedProjVariable K i ∈ changedGrading K 1 :=
  (shiftedScalarMap K).map_mem (ProjectiveSmoothing.variableClass_degree_one K i)

private abbrev localDegree (i j : Fin 3) : localCoords K i j ∈ changedGrading K 1 :=
  (sourceMap K i).map_mem (MvPolynomial.isHomogeneous_X K j)

private theorem originalVar_cover :
    (⨆ j, coordinateOpen (changedGrading K) (markedProjVariable K) j) = ⊤ :=
  gradedMap_positiveCover (ProjectiveSmoothing.grading K) (changedGrading K) (shiftedScalarMap K)
    (scalarExtendedIrrelevant_le_map (S := markedBaseRing K) (ProjectiveSmoothing.grading K))
    (ProjectiveSmoothing.variableClass K) (ProjectiveSmoothing.standardCharts_cover K)

private theorem localCoords_span (i : Fin 3) :
    Ideal.span (Set.range (localCoords K i)) = Ideal.span (Set.range (markedProjVariable K)) := by
  have hr : Set.range (localCoords K i) = Set.range (markedProjLogCoordinate K) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨markedLogCoordinatePermutation i j, (localCoords_X K i j).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨l, hl⟩ := (markedLogCoordinatePermutation i).surjective j
      exact ⟨l, (localCoords_X K i l).trans (congrArg (markedProjLogCoordinate K) hl)⟩
  rw [hr, markedProjLogCoordinate_span]

private theorem localCoords_cover (i : Fin 3) :
    (⨆ j, coordinateOpen (changedGrading K) (localCoords K i) j) = ⊤ :=
  gradedProjectiveCover_of_span_eq (changedGrading K) (markedProjVariable K) (localCoords K i)
    (localCoords_span K i).symm (originalVar_cover K)

private def changedPositiveLineIso (i : Fin 3) :
    (Scheme.Modules.pullback (localProjMap K i)).obj (absoluteLogarithmicPlanePositive K) ≅
      (Scheme.Modules.pullback (changedProjection K)).obj (conicO1 K) :=
  gradedMap_positivePullbackIso (targetGrade K) (changedGrading K) (sourceMap K i)
      (sourceMap_relevant K i) MvPolynomial.X (MvPolynomial.isHomogeneous_X K)
      (localCoords_cover K i) ≪≫
    (exists_positiveCoverComparison (changedGrading K) (localCoords K i) (markedProjVariable K)
      (localDegree K i) (varDegree K) (localCoords_cover K i) (originalVar_cover K)).choose ≪≫
    (gradedMap_positivePullbackIso (ProjectiveSmoothing.grading K) (changedGrading K)
      (shiftedScalarMap K)
      (scalarExtendedIrrelevant_le_map (S := markedBaseRing K) (ProjectiveSmoothing.grading K))
      (ProjectiveSmoothing.variableClass K) (ProjectiveSmoothing.variableClass_degree_one K)
      (originalVar_cover K)).symm

/-- The positive fixed-plane line, pulled back by the actual local map, is
the original relative log Ext line with the original normalization. -/
def actualMarkedLogarithmicLocalPositiveIso (i : Fin 3) :
    (Scheme.Modules.pullback (actualMarkedLogarithmicLocalMap K i)).obj
      (absoluteLogarithmicPlanePositive K) ≅ logExt K :=
  (Scheme.Modules.pullbackCongr (actualMarkedLogarithmicLocalMap_factor K i)).app _ ≪≫
    ((Scheme.Modules.pullbackComp (actualMarkedLogarithmicProjIso K).hom
      (localProjMap K i)).app _).symm ≪≫
    (Scheme.Modules.pullback (actualMarkedLogarithmicProjIso K).hom).mapIso
      (changedPositiveLineIso K i) ≪≫
    (Scheme.Modules.pullbackComp (actualMarkedLogarithmicProjIso K).hom
      (changedProjection K)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (actualMarkedLogarithmicProjIso_total K)).app _ ≪≫
    positiveLogIso K

end WP.Geometry.GlobalConormal
