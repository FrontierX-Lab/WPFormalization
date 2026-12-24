import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFibrePosition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreReadoutOrientation

/-! The real Jacobian is nonnegative when the actual position is read along the slice. -/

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


def readout (b : Model (WP.dimension g (n + 1)) → ℂ) (t : RealModel 1) :=
  axisR.symm (b (traceChart hr i j x l t))

theorem readout_nonneg (hw : w ∈ (A).active x l) {b : Model (WP.dimension g (n + 1)) → ℂ}
    (hb : AnalyticAt ℂ b (traceChart hr i j x l w)) :
    DifferentiableAt ℝ (readout hr i j x l b) w ∧
      0 ≤ (fderiv ℝ (readout hr i j x l b) w).det := by
  obtain ⟨ho,hn,hs,he⟩ := (A).labelled l _ hw.1
  let a := ((A).key l).arrow
  let f := (G₀).onChart I₀
  let B := (A).part l
  let r := complexify (WP.dimension g n)
  let y := traceChart hr i j x l w
  have hq (v : RealModel (WP.dimension g (n + 1))) :
      r ((F₀).onChart I₀ v) = f (q v) :=
    r.apply_symm_apply _
  rw [SheetKey.move,Arrow.homeo_source] at hs
  change r ((F₀).onChart I₀ (B.fn _)) ∈ a.branch.change.source at hs
  rw [hq] at hs
  have hy : AnalyticAt ℂ (a.branch.change ∘ f) y :=
    (a.branch.analytic _ hs).comp ((G₀).analytic I₀ y (traceChart_mem hr i j x l hw))
  refine readout_orientation D₀ B hw.1 ho hn hy hb ?_
  filter_upwards [he] with t ht
  change r.symm (a.branch.change (r ((F₀).onChart I₀ (B.fn t)))) = _ at ht
  rw [hq] at ht
  exact ht
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
