import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPeriodNef
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPositiveGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! The common realization needs only the cusp charts and the primitive boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Physical.Holonomy.Goldman.Periods

def CuspReadings : Prop :=
  ∀ (g n : ℕ) (hs : WP.Stable g n), 0 < WP.dimension g n → CuffInput hs

theorem closed_of_readings (w : CuspReadings) : ClosedPairing := by
  intro g hg
  have hs : WP.Stable g 0 := by unfold WP.Stable; omega
  exact (Physical.cusp_volume hs (w g 0 hs)).2

def zeroGeometry (b : Descendant.PrimitiveBoundary) (w : CuspReadings) :
    WeilPeterssonGeometry.{0,0} (actualPsiTheory b) :=
  actualWeilPeterssonGeometryOfVolumeComparison (geometricIntersection b)
    (volume_iff_boundary.mpr ⟨b,closed_of_readings w⟩)

variable (b : Descendant.PrimitiveBoundary) (w : CuspReadings)

theorem zero_parent :
    (zeroGeometry b w).toIntersectionRealization = geometricIntersection b := rfl

theorem zero_classes :
    (zeroGeometry b w).classes = cohomologyData := rfl

theorem zero_wp {g n : ℕ} (hs : WP.Stable g n) :
    HasCuffClass hs ((zeroGeometry b w).classes g n) :=
  (Physical.cusp_volume hs (w g n hs)).1

theorem zero_measured : cuspVolume (zeroGeometry b w) = measuredCusp := rfl

theorem zero_nef {g : ℕ} (hg : 2 ≤ g) (h : SurfaceCuts g hg) :
    (geometricNef b hg h).realization = (zeroGeometry b w).toIntersectionRealization := rfl

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
