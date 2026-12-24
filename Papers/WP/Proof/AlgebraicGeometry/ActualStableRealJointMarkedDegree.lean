import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRetainedDegree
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


theorem marked_degree
    (J : Aligned (markedProjection hr).map U₀ V₀ D D₀) (ho : Oriented D)
    (b : AtlasUnion.Connections S₀) (i : Fin (n + 1)) (r : ℝ)
    (h : moments hr D (b i) r) : HasDegree T₀ U₀ V₀ (C₀ i) r :=
  (degree_change T₀ U₀ V₀ (C₀ i) (b i) r).mpr
    (J.of_vertical (F := T₀) (hr := hr) ho (b i) r h)

theorem retained_one
    (J : Aligned (markedProjection hr).map U₀ V₀ D D₀) (ho : Oriented D)
    (b : AtlasUnion.Connections S₀) (i : Fin n)
    (h : moments hr D (b i.succ) 1) :
    HasDegree T₀ U₀ V₀ (exceptionConnection (connections hr) C₀ T₀ i) 1 :=
  (retained_degree T₀ U₀ V₀ (connections hr) C₀ hr i 1).mpr
    (marked_degree hr D J ho b i.succ 1 h)

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
