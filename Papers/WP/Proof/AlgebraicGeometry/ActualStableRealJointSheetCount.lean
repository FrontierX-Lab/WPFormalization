import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointBySmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSliceTarget

/-! Slices of the chosen projection correspond to marked isomorphisms over smooth targets. -/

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


local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀





local notation "q" => complexify (WP.dimension g (n + 1))
local notation "H" => Clutch.Contract.stableSystem hr


variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)

def sheets := selection F₀ D₀ Src Dst

theorem sheet_count (x : RealModel (WP.dimension g n))
    (y : RealModel (WP.dimension g (n + 1)))
    (hx : (Dst).realWeight x ≠ 0) (hy : (Src).realWeight y ≠ 0)
    (h : Smooth ((domains hr).curve (Dst).target (complexify _ x)).prestable.projection)
    (a : (domains hr).curve ((F₀).onIndex (Src).target)
      (complexify _ ((F₀).onChart (Src).target y)) ⟶
        (domains hr).curve (Dst).target (complexify _ x)) :
    ∃! t, (sheets hr i j).realizes hx hy a t := by
  have hs : Smooth ((domains hr).curve ((F₀).onIndex (Src).target)
      (complexify _ ((F₀).onChart (Src).target y))).prestable.projection := by
    rw [← a.hom_over]
    infer_instance
  apply (sheets hr i j).represents hx hy a
  apply rank_smooth_real hr (Src).target ((Src).inside ((Src).supportReal hy))
  change Smooth ((domains hr).curve ((forget hr).onIndex (Src).target)
    (complexify _ ((complexify _).symm
      ((forget hr).onChart (Src).target (complexify _ y))))).prestable.projection at hs
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  exact hs
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
