import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedFrames

/-! Real relative frames from the fibre coordinate and the lateral derivative of its extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} {hr : 2 < 2 * g + n}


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


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀





local notation "q" => complexify (WP.dimension g (n + 1))


variable {j : Fin (finite_base hr).choose} {x : RealModel (WP.dimension g n)}
local notation "Dst" => FiniteCover.normalized R₀ U₀ j

namespace Mixed

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "ε" => Pi.basisFun ℝ (Fin 2)

def affineFrame (L : RealModel 1 →L[ℝ] RealModel 1) (M : RealModel dd →L[ℝ] ℂ) :
    RealModel ee →L[ℝ] Model dd × ℂ :=
  ((fderiv ℝ ((changeMap R₀).onChart (Dst).target) x).comp (projection D₀)).prod
    (M.comp (projection D₀) + axisR.toContinuousLinearMap.comp (L.comp (lastPair D₀)))

theorem frame_first (L : RealModel 1 →L[ℝ] RealModel 1) (M : RealModel dd →L[ℝ] ℂ)
    (t : Fin (2 * dd)) :
    (affineFrame (hr := hr) (j := j) (x := x) L M
      (Collision.FibrePatch.horizontal D₀ t)).1 = along R₀ (Dst).target x t := by
  change fderiv ℝ ((changeMap R₀).onChart (Dst).target) x
    (projection D₀ (adaptedBasis D₀ (finSumFinEquiv (.inl t)))) = _
  rw [proj_first]
  rfl

theorem frame_last (L : RealModel 1 →L[ℝ] RealModel 1) (M : RealModel dd →L[ℝ] ℂ)
    (t : Fin 2) :
    affineFrame (hr := hr) (j := j) (x := x) L M (Collision.FibrePatch.vertical D₀ t) =
      ver (Model dd) (axisR (L (ε t))) := by
  simp [affineFrame,proj_last,lastPair_vertical,ver]

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
