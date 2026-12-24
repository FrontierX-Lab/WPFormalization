import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothBase
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreExtractWeight

/-! Compute the vertical integral only on smooth curves with positive target weight. -/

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


local notation "B₁" => subdivision D₀ U₀ V₀ (regular hr)

def cutRead (β : (realDiagram S₀).forms 2)
    (j : Fin (finite_base hr).choose) (x : RealModel (WP.dimension g n)) :=
  ∑ i, ∫ y, unweighted D₀ V₀ B₁ β i j (x,y) ∂parameterMeasure

theorem split_read (β : (realDiagram S₀).forms 2) (j : Fin (finite_base hr).choose)
    (x : RealModel (WP.dimension g n)) :
    (∑ i, ∫ y, verticalDensity D₀ V₀ B₁ β i j (x,y) ∂parameterMeasure) =
      cutRead hr β j x * ((baseCover hr).normalized R₀ j).realWeight x := by
  unfold cutRead
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    extract_weight (regular hr) D₀ U₀ V₀ β i j (x,y))

def onSmooth (β : (realDiagram S₀).forms 2) (r : ℝ) : Prop :=
  ∀ j x, let u := (baseCover hr).normalized R₀ j
    0 < u.realWeight x →
    Smooth ((domains hr).curve u.target (complexify _ x)).prestable.projection →
    cutRead hr β j x = r

theorem degree_on_smooth {L : OpenComplexLineFrames (realDiagram S₀)}
    (c : OpenComplexLineConnection (realDiagram S₀) L) (r : ℝ)
    (h : onSmooth hr c.curvature r) : HasDegree T₀ U₀ V₀ c r := by
  apply (selected_aligned (regular hr) D₀ U₀ V₀).of_vertical
    (F := T₀) (hr := hr) (selected_oriented (regular hr) D₀ U₀ V₀) c r
  intro j
  let u := (baseCover hr).normalized R₀ j
  filter_upwards [ae_curve hr u.target] with x hx
  rw [split_read]
  by_cases hz : u.realWeight x = 0
  · change _ * u.realWeight x = _ * u.realWeight x
    rw [hz,mul_zero,mul_zero]
  have hp : 0 < u.realWeight x := lt_of_le_of_ne (u.nonneg _) (Ne.symm hz)
  rw [h j x hp (hx (u.inside (u.supportReal hz)))]
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
