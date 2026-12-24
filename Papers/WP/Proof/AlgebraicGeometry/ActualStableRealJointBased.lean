import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActiveLift

/-! The point of a fixed smooth curve represented by a labelled active slice. -/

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


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

abbrev Weighted := {y : RealModel (WP.dimension g (n + 1)) // (Src).realWeight y ≠ 0}

abbrev Based := Σ y : Weighted hr i,
  ((domains hr).curve ((G₀).onIndex I₀) ((G₀).onChart I₀ (q y.val)) ⟶ B₀)

def adjust (y : Weighted hr i) :
    ((domains hr).curve ((F₀).onIndex I₀) (complexify _ ((F₀).onChart I₀ y.val)) ⟶ B₀) ≃
    ((domains hr).curve ((G₀).onIndex I₀) ((G₀).onChart I₀ (q y.val)) ⟶ B₀) := by
  change ((domains hr).curve ((G₀).onIndex I₀)
    (complexify _ ((complexify _).symm ((G₀).onChart I₀ (q y.val)))) ⟶ B₀) ≃ _
  rw [ContinuousLinearEquiv.apply_symm_apply]

def based : MarkedLift hr i j x ≃ Based hr i j x :=
  Equiv.sigmaCongrRight (adjust hr i j x)

def anchored (t : Active hr i j x) : Based hr i j x :=
  based hr i j x (label hr i j x t)

theorem anchored_bijective (hx : (Dst).realWeight x ≠ 0)
    (h : Smooth (B₀).prestable.projection) : Function.Bijective (anchored hr i j x) :=
  (based hr i j x).bijective.comp (label_bijective hr i j x hx h)

def lift (t : Based hr i j x) : Forget.Fibre.Lift hr B₀ :=
  (G₀).fixed I₀ ((Src).inside ((Src).supportReal t.1.property)) t.2

def position (t : Active hr i j x) : Point (B₀).prestable.curve :=
  (lift hr i j x (anchored hr i j x t)).point

theorem position_over (t : Active hr i j x) :
    position hr i j x t ≫ (B₀).prestable.projection = 𝟙 _ :=
  (lift hr i j x (anchored hr i j x t)).section_eq
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
