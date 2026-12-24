import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAnchorTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLocatedUnity

/-! On a single sheet the target identification does not vary with the vertical parameter. -/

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

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


def traceChart (z : RealModel 1) := q ((A).slice x l z)

theorem traceChart_mem (hw : w ∈ (A).active x l) :
    traceChart hr i j x l w ∈ ((source hr) I₀).coordinates.domain :=
  (Src).inside ((Src).supportReal ((A).positive_source hw))

theorem traceChart_constant (hw : w ∈ (A).active x l) :
    ∀ᶠ t in 𝓝 w, (G₀).onChart I₀ (traceChart hr i j x l t) =
      (G₀).onChart I₀ (traceChart hr i j x l w) := by
  filter_upwards [(A).constant_base hw] with t ht
  exact (complexify _).symm.injective ht

theorem traceChart_continuous (hw : w ∈ (A).active x l) :
    ContinuousAt (traceChart hr i j x l) w :=
  (q).continuousAt.comp ((A).slice_deriv hw).continuousAt

def traceIso (hw : w ∈ (A).active x l) :
    (domains hr).curve ((G₀).onIndex I₀) ((G₀).onChart I₀ (traceChart hr i j x l w)) ⟶ B₀ :=
  (anchored hr i j x ⟨(l,w),hw⟩).2

theorem trace_position (hw : w ∈ (A).active x l) (hz : z ∈ (A).active x l) :
    position hr i j x ⟨(l,z),hz⟩ = (G₀).atPoint I₀ (traceChart_mem hr i j x l hz)
      (projected_eq hr i j x l hw hz) (traceIso hr i j x l hw) := by
  change ((G₀).fixed I₀ (traceChart_mem hr i j x l hz)
    (anchored hr i j x ⟨(l,z),hz⟩).2).point = _
  rw [anchor_eq hr i j x l hw hz]
  rfl
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
