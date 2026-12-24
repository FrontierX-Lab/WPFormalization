import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPeriodExpansion

/-! All local forgetful inputs are available for one-point descent and the physical projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


open WP.NefFoundations

variable (b : Descendant.PrimitiveBoundary)

def geometricNef (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    OnePointNefRealization.{0} (actualPsiTheory b) g where
  realization := geometricIntersection b
  calculus := {
    Nef := twoClassCone ((cohomologyData g 1).psi 0) (cohomologyData g 1).kappa₁
    teissier := (canonical_pencil hg h).teissier }
  psi_nef := ⟨1,0,zero_le_one,le_rfl,by simp [geometricIntersection]⟩
  kappa_nef := ⟨0,1,le_rfl,zero_le_one,by simp [geometricIntersection]⟩

include b in
theorem onepoint_from_cuts (P : WP.PsiTheory) (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  rw [WP.PsiTheory.eq_of_unique P (actualPsiTheory b)]
  exact ⟨geometricNef b hg h⟩

def geometryFromPeriods (p : PeriodComparison) : WeilPeterssonGeometry.{0,0} (actualPsiTheory b) :=
  physicalGeometry (Physical.Holonomy.Goldman.Periods.positive_measured p).all
    (fun _ _ hs => Drop.Extension.forgetful_actual hs) (sorted_of_boundary b) (actualPsiTheory b)

theorem periods_parent (p : PeriodComparison) :
    (geometryFromPeriods b p).toIntersectionRealization = geometricIntersection b := rfl

theorem geometricNef_common (hg : 2 ≤ g) (h : SurfaceCuts g hg) (p : PeriodComparison) :
    (geometricNef b hg h).realization = (geometryFromPeriods b p).toIntersectionRealization :=
  (periods_parent b p).symm

theorem periods_cusp (p : PeriodComparison) :
    cuspVolume (geometryFromPeriods b p) = measuredCusp := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
