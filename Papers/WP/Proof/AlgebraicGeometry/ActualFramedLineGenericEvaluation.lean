import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGenericCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjChart
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGradeCoordinates

/-! The original framed section ring is evaluated at its actual generic coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] {ι : Type}
    (q : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j)) (i : ι)

private abbrev win := (⊤ : X.Opens) ⊓ O i

variable [Nonempty (win O i)]

/-- The actual frame coefficient evaluated at the original generic point in every degree. -/
def actualFramedLineGenericEvaluation :
    letI := actualFramedLineGenericGround q O i
    actualAffineSectionRing q O u →ₐ[K] X.functionField := by
  letI := actualFramedLineGenericGround q O i
  let g := X.germToFunctionField (win O i)
  let w := actualZariskiLineSectionRing_chart O u i
  refine
    { toRingHom := g.hom.comp w
      commutes' := fun a => ?_ }
  rw [actualAffineSectionRing_algebraMap]
  change g (w (actualZariskiLineSectionRing_structureMap O u (affineGroundConstantsTop q a))) =
    g (affineGroundConstants q (win O i) a)
  rw [actualZariskiLineSectionRing_chart_structureMap]
  have htop : affineGroundConstants q ⊤ = affineGroundConstantsTop q :=
    congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) q.appLE_eq_app
  rw [← htop]
  have h := ConcreteCategory.congr_hom
    (affineGroundConstants_restrict q (show win O i ≤ ⊤ from le_top)) a
  exact congrArg g h

/-- Evaluation on a homogeneous component is the same original generic coefficient. -/
theorem actualFramedLineGenericEvaluation_grade (d : ℕ)
    (s : actualAffinePowerSections q O u d) :
    letI := actualFramedLineGenericGround q O i
    actualFramedLineGenericEvaluation q O u i
      (actualAffineSectionRing_gradeCoordinates q O u d s).val =
      actualFramedLineGenericCoefficient q O u i d s := by
  let := actualFramedLineGenericGround q O i
  rw [actualAffineSectionRing_gradeCoordinates_val]
  change X.germToFunctionField (win O i)
    (actualZariskiLineSectionRing_chart O u i
      (DirectSum.of (actualZariskiLinePowerSections O u) d s)) =
      X.germToFunctionField (win O i) (s.val i)
  rw [actualZariskiLineSectionRing_chart_of]

end WP.AlgebraicGeometry.MarkedCurves
