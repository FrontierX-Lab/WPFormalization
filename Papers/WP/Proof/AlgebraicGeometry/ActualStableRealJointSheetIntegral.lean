import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActiveLift

/-! Integrate the two-form over the active source sheets of the fixed smooth fibre. -/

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


local notation "A" => sheets hr i j

variable (x : RealModel (WP.dimension g n))


variable (β : (realDiagram (arrows hr)).forms 2)

def absolutely : Prop :=
  (∀ l, Integrable ((sheets hr i j).integrand β x l)) ∧
    Summable (fun l => ∫ w, ‖(sheets hr i j).integrand β x l w‖)

def readSource : ℝ := ∑' l, ∫ w, (sheets hr i j).integrand β x l w

theorem cutRead_eq (ha : ∀ k, absolutely hr k j x β) :
    cutRead hr β j x = ∑ k, readSource hr k j x β := by
  unfold cutRead
  exact Finset.sum_congr rfl fun k _ =>
    sum_sheets (regular hr) D₀ U₀ V₀ β k j x (ha k).1 (ha k).2

theorem from_sheets (r : ℝ)
    (hs : ∀ k y, let u := (baseCover hr).normalized R₀ k
      0 < u.realWeight y →
      Smooth ((domains hr).curve u.target (complexify _ y)).prestable.projection →
      (∀ l, absolutely hr l k y β) ∧ (∑ l, readSource hr l k y β) = r) :
    onSmooth hr β r := by
  intro k y u hp hh
  obtain ⟨ha,he⟩ := hs k y hp hh
  exact (cutRead_eq hr k y β ha).trans he
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
