import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCorrection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSquareIndependent

/-! Choice of geometric representatives for the relative tests on the actual stabilization. -/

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


open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

variable (D : Subdivision (WP.dimension g (n + 1))
  (finite hr).choose (finite_base hr).choose)


set_option maxHeartbeats 1700000 in
-- Fix the frame before elaborating the determinant connection.
theorem square_with
    (J : Aligned (markedProjection hr).map U₀ V₀ D D₀) (ho : Oriented D)
    (b : AtlasUnion.Connections S₀)
    (t : AtlasUnion.LogConnection R₀ (frames hr))
    (ξ : (realDiagram S₀).forms 3) (η : (realDiagram R₀).forms 1)
    (hq : MatrixTest D₀ V₀ U₀ D
      ((realDiagram S₀).wedge (b 0).curvature (b 0).curvature + (realDiagram S₀).differential 3 ξ)
      (t.curvature + (realDiagram R₀).differential 1 η)) :
    SquareTest T₀ U₀ V₀ C₀ Z₀ := by
  apply (Descent.square_change (A := frames hr) T₀ U₀ V₀ C₀ b Z₀ t).mpr
  exact Aligned.of_corrected (F := T₀) (hr := hr) (A := frames hr) J ho b t ξ η hq

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
