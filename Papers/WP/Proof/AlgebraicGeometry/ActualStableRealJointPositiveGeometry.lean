import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedColumn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveApproximation

/-! The remaining positive-dimensional geometric inputs to the original WP interface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut


def PositiveColumns : Prop :=
  ∀ g n, ∀ h : WP.Stable g n, Drop.positiveColumn h

theorem PositiveColumns.forgetful (f : PositiveColumns) :
    ∀ g n, WP.Stable g n → GermForgetful g n :=
  fun g n hs => Drop.from_positive hs (f g n hs)

variable (h : PositiveApproximation) (f : PositiveColumns) (s : Descendant.PrimitiveBoundary)

def positiveTheory : WP.PsiTheory :=
  physicalTheory h.all f.forgetful (sorted_of_boundary s)

def positiveIntersection (P : WP.PsiTheory) : IntersectionRealization.{0} P :=
  physicalIntersection h.all f.forgetful (sorted_of_boundary s) P

def positiveGeometry (P : WP.PsiTheory) : WeilPeterssonGeometry.{0,0} P :=
  physicalGeometry h.all f.forgetful (sorted_of_boundary s) P

theorem positive_psi : (positiveTheory h f s).psi = geometricPsi := rfl

theorem positive_intersection (P : WP.PsiTheory) :
    (positiveGeometry h f s P).toIntersectionRealization = positiveIntersection h f s P := rfl

theorem positive_mixed (P : WP.PsiTheory) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral ((positiveGeometry h f s P).classes g n) m d = actualMixed hr m d :=
  physical_mixed hr h.all f.forgetful (sorted_of_boundary s) P m d

theorem positive_measure (P : WP.PsiTheory) (L : Fin n → ℝ)
    (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    ((positiveGeometry h f s P).wpMeasure g n L).map (actualWPStableModuliEquiv g n L hs hL) =
      actualWPStableMeasure g n hs L hL :=
  physical_measure h.all f.forgetful (sorted_of_boundary s) P L hs hL


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
