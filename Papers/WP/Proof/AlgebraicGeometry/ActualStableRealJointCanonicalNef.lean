import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCommonCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSurfaceCuts

/-! A common one-point calculus from the actual compact mixed pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


open WP.NefFoundations

theorem canonical_pencil (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    let D := cohomologyData g 1
    OneCurvePencil ℂ D.integral (D.psi 0) D.kappa₁ (WP.dimension g 1) := by
  rw [cohomologyData_stable (show WP.Stable g 1 by unfold WP.Stable; omega)]
  exact h

variable (b : Descendant.PrimitiveBoundary) (f : PositiveColumns)

def canonicalNef (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    OnePointNefRealization.{0} (actualPsiTheory b) g where
  realization := canonicalIntersection b f
  calculus := {
    Nef := twoClassCone ((cohomologyData g 1).psi 0) (cohomologyData g 1).kappa₁
    teissier := (canonical_pencil hg h).teissier }
  psi_nef := ⟨1,0,zero_le_one,le_rfl,by simp [canonicalIntersection, actualJointIntersection]⟩
  kappa_nef := ⟨0,1,le_rfl,zero_le_one,by simp [canonicalIntersection, actualJointIntersection]⟩

theorem canonicalNef_common (hg : 2 ≤ g) (h : SurfaceCuts g hg) (q : PositiveApproximation) :
    (canonicalNef b f hg h).realization = (actualPsiGeometry b q f).toIntersectionRealization :=
  canonicalIntersection_eq b f q

include b f in
theorem onepoint_of_boundary_and_columns (P : WP.PsiTheory)
    (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  rw [WP.PsiTheory.eq_of_unique P (actualPsiTheory b)]
  exact ⟨canonicalNef b f hg h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
