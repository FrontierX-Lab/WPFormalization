import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCohomologyDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZAssembly

/-! The whole dependently typed family is independent of the choice of cusp potentials. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


theorem cohomologyData_unique (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    (hs : WP.Stable g n) : D g n = cohomologyData g n := by
  obtain ⟨w,c,e⟩ := H g n hs
  rw [e, cohomologyData_stable hs]
  exact classesFromCusp_eq hs _ _ _ _

theorem cohomologyData_unique_family (a : CuspRepresentatives) :
    jointClasses a = cohomologyData := by
  funext g n
  by_cases hs : WP.Stable g n
  · exact cohomologyData_unique _ (jointClasses_atlas a) hs
  rfl

theorem cohomologyData_physical (h : PhysicalApproximation) :
    physicalClasses h = cohomologyData :=
  cohomologyData_unique_family _

variable (b : Descendant.PrimitiveBoundary) (f : PositiveColumns)

def canonicalIntersection : IntersectionRealization.{0} (actualPsiTheory b) :=
  actualJointIntersection b cohomologyData cohomologyData_atlas f

theorem canonicalIntersection_eq (h : PositiveApproximation) :
    canonicalIntersection b f = (actualPsiGeometry b h f).toIntersectionRealization := by
  rw [← actualJointIntersection_physical]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
