import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalDilaton
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMixedMatrix

/-! The selected subdivision and its mixed coefficients on positive smooth fibres. -/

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



local notation "D" => subdivision D₀ U₀ V₀ (regular hr)
variable (i : Fin (finite hr).choose) (j : Fin (finite_base hr).choose)
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
variable (x : RealModel (WP.dimension g n))


theorem weight_zero (β : (realDiagram S₀).forms 4)
    (hx : (Dst).realWeight x = 0) (y : Parameter) :
    Collision.FibrePatch.weighted D₀ V₀ D β i j (x,y) = 0 := by
  let B := (D).patch i j y.1
  let z := coordinates D₀ (x,y.2)
  unfold Collision.FibrePatch.weighted
  dsimp only
  by_cases hz : z ∈ B.dom
  · have hq : B.share (B.fn z) = 0 := by
      by_contra hh
      have hw : (B.share (B.fn z) : ℝ) = (Dst).realWeight (projection D₀ z) :=
        (selection (markedProjection hr).map D₀ Src Dst).sequence_weight _ hz hh
      rw [show projection D₀ z = x from projection_coordinates D₀ (x,y.2),hx] at hw
      exact hh (by exact_mod_cast hw)
    rw [Set.indicator_of_mem hz]
    change ((B.share (B.fn z) : ℝ) * (Src).realWeight (B.fn z)) • _ = _
    rw [hq]
    simp
  exact Set.indicator_of_notMem hz _

theorem mixed_zero (β : (realDiagram S₀).forms 4)
    (hx : (Dst).realWeight x = 0) :
    mixedAt D₀ V₀ D β j x ∧ ∀ a b, entries D₀ V₀ D β j x a b = 0 := by
  have hh := fun i => weight_zero hr i j x β hx
  constructor
  · intro i
    simp only [hh,map_zero]
    exact integrable_zero _ _ _
  intro a b
  simp [entries,hh]

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
