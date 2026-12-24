import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapZero
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapTensor

/-! Compact box integrals evaluated at all tensor interpolation nodes. -/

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

open WP.Geometry.Cohomology
open Drop ManyCap JointCap OpenSmoothChartArrows
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed Function
open MeasureTheory WP.External.TopPairing
attribute [local instance] finiteType


open Transfer
variable {g n m d : ℕ} (hr : 2 < 2 * g + n)

theorem joint_grid (N : Scalar (stable_succ (ManyCap.more hr m)) 0)
    (H : Height (stable_succ (ManyCap.more hr m))) (h : BoundedChart (ManyCap.more hr m) N H)
    (e : Fin (m + 1) ↪ Fin n) (ε : Fin (m + 1) → ℝ) :
    HighCap.grid (d := d) e (boundaryValue g n) =
      (fun j => ManyCap.corners (ManyCap.radii j) (fun z =>
        ManyCap.atlasMass (ManyCap.more hr m) N
          (ManyCap.sumCap (ManyCap.more hr m) e ε z))) := by
  funext j
  refine (ManyCap.joint_box hr e ε (ManyCap.radii j) 0 (fun _ => rfl)).trans ?_
  exact congrArg (ManyCap.corners (ManyCap.radii j)) (funext (ManyCap.bundle_zero hr N H h e ε))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
