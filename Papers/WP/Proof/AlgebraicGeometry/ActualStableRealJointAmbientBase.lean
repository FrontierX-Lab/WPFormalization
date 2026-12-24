import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLabelAnchor
/-! The ambient projection is the prescribed base coordinate on an entire real neighbourhood. -/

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


local notation "J₀" => Projection.onIndex G₀ I₀
local notation "q₀" => complexify (WP.dimension g n)
local notation "Y₀" => Projection.onChart G₀ I₀ (traceChart hr i j x l w)
local notation "L" => Blocks.key A l

local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "p₀" => coordinates D₀ (x,w)
local notation "U" => Blocks.part A l

def realLift (p : RealModel ee) := q ((U).fn p)

local notation "r₀" => realLift hr i j l

theorem realLift_deriv (hw : w ∈ (A).active x l) :
    HasFDerivAt (r₀) ((q).toContinuousLinearMap.comp ((U).deriv p₀)) p₀ :=
  (q).hasFDerivAt.comp _ (((U).differentiable _ hw.1).hasFDerivAt ((A).labelled l _ hw.1).2.1)

theorem ambient_base (hw : w ∈ (A).active x l)
    (D : Forget.Fibre.Patch (forget hr) (targetCurve hr j x))
    (hx : q₀ x ∈ (domains hr (Dst).target).coordinates.domain)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw))
    (ha : D.a 0 = traceChart hr i j x l w) :
    ∀ᶠ p in 𝓝 (p₀), (D.ambient R₀ hx ((r₀) p)).1 = q₀ (projection D₀ p) := by
  have hc : ContinuousAt ((G₀).onChart D.i) (D.a 0) :=
    (analyticAt_fst.comp (D.pair_analytic (Metric.mem_closedBall_self D.disk.pos.le))).continuousAt
  rw [ha,hi] at hc
  have ht : Tendsto ((G₀).onChart I₀ ∘ (r₀)) (𝓝 (p₀)) (𝓝 (Y₀)) :=
    hc.tendsto.comp (realLift_deriv hr i j x l hw).continuousAt.tendsto
  filter_upwards [ht.eventually (gate_label hr i j x l hw D hx hi hy hu),
    ((A).labelled l _ hw.1).2.2.2] with p hp hp'
  change (D.gate R₀ hx).branch.change ((G₀).onChart D.i ((r₀) p)) = _
  rw [hi,← hp']
  rw [Function.comp_apply] at hp
  rw [hp]
  change _ = q₀ ((q₀).symm ((L).arrow.branch.change
    (q₀ ((q₀).symm ((G₀).onChart I₀ ((r₀) p))))))
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
