import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchKey
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchThrough
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFibrePosition
/-! Identify the comparison point of the marked real sheet with the complex anchor. -/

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

theorem adjust_heq (y : Model (WP.dimension g n))
    (a : (domains hr).curve J₀ (q₀ ((q₀).symm y)) ⟶ B₀) :
    HEq (adjustAt hr i j x y a) a := by
  have aux {α β : Type} (e : α = β) (v : α) :
      HEq ((cast (congrArg (· ≃ β) e.symm) (Equiv.refl β)) v) v := by
    subst β
    rfl
  exact aux (congrArg (fun z => (domains hr).curve J₀ z ⟶ B₀) ((q₀).apply_symm_apply y)) a

theorem label_heq (hw : w ∈ (A).active x l) :
    HEq (traceIso hr i j x l hw) (label hr i j x ⟨(l,w),hw⟩).2 :=
  adjust_heq hr i j x Y₀ (label hr i j x ⟨(l,w),hw⟩).2

theorem gate_label (hw : w ∈ (A).active x l)
    (D : Forget.Fibre.Patch (forget hr) (targetCurve hr j x))
    (hx : q₀ x ∈ (domains hr (Dst).target).coordinates.domain)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw)) :
    (D.gate R₀ hx).branch.change =ᶠ[𝓝 (Y₀)] (L).arrow.branch.change := by
  have h := (label_spec hr i j x ((A).positive_target hw) ⟨(l,w),hw⟩).2.2
  have hs := ((A).labelled l _ hw.1).2.2.1
  rw [SheetKey.move,Arrow.homeo_source] at hs
  let y := q₀ ((q₀).symm (Y₀))
  have he : y = Y₀ := (q₀).apply_symm_apply _
  have hh : (D.gate R₀ hx).branch.change =ᶠ[𝓝 y] (L).arrow.branch.change :=
    D.gate_germ R₀ hx hi (hy.trans he.symm) (hu.trans (label_heq hr i j x l hw)) (L)
      hs ((F₀).mapsChart _ (traceChart_mem hr i j x l hw)) h
  rwa [he] at hh
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
