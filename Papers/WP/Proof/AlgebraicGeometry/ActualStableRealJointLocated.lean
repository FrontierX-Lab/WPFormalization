import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSourceArrows

/-! The source arrows over a fixed point of a smooth fibre are counted separately. -/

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


variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
variable [Smooth (targetCurve hr j x).prestable.projection]

abbrev Located := {t : Active hr i j x // B.point = position hr i j x t}

def selected (t : Located hr i j x B) : Hits hr i j x B :=
  ⟨anchored hr i j x t.val,t.property⟩

theorem selected_bijective (hx : (Dst).realWeight x ≠ 0) :
    Function.Bijective (selected hr i j x B) := by
  have hb := anchored_bijective hr i j x hx inferInstance
  constructor
  · exact fun _ _ he => Subtype.ext (hb.1 (congrArg Subtype.val he))
  rintro ⟨u,hu⟩
  obtain ⟨t,rfl⟩ := hb.2 u
  exact ⟨⟨t,hu⟩,rfl⟩

def locatedArrow (t : Located hr i j x B) : Arrivals hr i j x B :=
  arrival hr i j x B (selected hr i j x B t)

theorem locatedArrow_bijective (hx : (Dst).realWeight x ≠ 0) :
    Function.Bijective (locatedArrow hr i j x B) :=
  (arrival_bijective hr i j x B).comp (selected_bijective hr i j x B hx)

theorem locatedArrow_source (t : Located hr i j x B) :
    (locatedArrow hr i j x B t).1.val = (A).slice x t.val.val.1 t.val.val.2 := rfl
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
