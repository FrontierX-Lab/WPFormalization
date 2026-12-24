import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCommonApplication

/-! One concrete realization for the original intersection and volume interfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

open Leading MeasureTheory

open WP.HigherOrder

def jointGeometry : WeilPeterssonGeometry.{0,0} jointTheory :=
  commonGeometry geometric_higher

theorem joint_intersection :
    jointGeometry.toIntersectionRealization =
      geometricIntersection (actual_boundary_from_three.mpr geometric_higher) ∧
    jointGeometry.classes = cohomologyData := by
  exact ⟨rfl, rfl⟩

theorem joint_volume (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal =
      ∑ d ∈ degreeTuples g n, geometricBracket (cohomologyData g n) d *
        ∏ i, L i^(2*d i)/((4 : ℝ)^(d i)*(2*d i+1).factorial) :=
  jointGeometry.volume_polynomial g n L hs hL

theorem joint_identifier :
    jointTheory.psi = geometricPsi ∧
    jointGeometry.toIntersectionRealization =
      geometricIntersection (actual_boundary_from_three.mpr geometric_higher) ∧
    jointGeometry.classes = cohomologyData ∧
    jointGeometry.Moduli = actualWPModuli ∧
    jointGeometry.wpMeasure = actualWPModuliMeasure ∧
    cuspVolume jointGeometry = measuredCusp ∧
    ∀ (g n : ℕ) (hs : Stable g n), HasCuffClass hs (jointGeometry.classes g n) :=
  common_identifier geometric_higher

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
