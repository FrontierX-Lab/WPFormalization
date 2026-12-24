import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLocalCuffData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberPhysicalTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPositiveGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Comparison on curves, retaining the hypotheses on the analytic and algebraic sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Physical.Holonomy.Goldman.Periods


def CurveData {g n : ℕ} (hs : WP.Stable g n) : Prop :=
  LocalCuffData hs ∧ Surface.AlgebraizesSurfaces hs ∧ Surface.AlgebraicMaps hs

theorem CurveData.comparison {g n : ℕ} {hs : WP.Stable g n} (h : CurveData hs) :
    let D := cohomologyData g n
    HasCuffClass hs D ∧ (actualWPModuliMeasure g n 0 Set.univ).toReal =
      D.integral (D.wpClass ^ WP.dimension g n) / (WP.dimension g n).factorial :=
  Physical.cusp_volume hs (fun _ => h.1.cuffs h.2.1 h.2.2)

theorem local_cusp
    (h : ∀ (g n : ℕ) (hs : WP.Stable g n), 0 < WP.dimension g n → CurveData hs) :
    CuspReadings := by
  intro g n hs hd
  obtain ⟨hw, ha, hm⟩ := h g n hs hd
  exact hw.cuffs ha hm

theorem samples_of_closed_curves (b : Descendant.PrimitiveBoundary)
    (h : ∀ (g : ℕ) (hs : WP.Stable g 0), CurveData hs) :
    Numerical.SampleIdentity := by
  have hz : ClosedPairing := by
    intro g hg
    exact (h g (by unfold WP.Stable; omega)).comparison.2
  exact ((Numerical.common_test (actualPsiTheory b)).mp
    (volume_iff_boundary.mpr ⟨b,hz⟩)).2

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
