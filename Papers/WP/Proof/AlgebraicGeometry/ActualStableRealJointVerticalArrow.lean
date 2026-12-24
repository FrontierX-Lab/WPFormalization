import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchReturn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointToDiskFrame
/-! Compare the true vertical read with the slice atlas by a single arrow. -/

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


local notation "r₀" => realLift hr i j l


open Metric Moving Moving.FibreIntegral
variable [Smooth (targetCurve hr j x).prestable.projection]
variable (hx : complexify (WP.dimension g n) x ∈
  (domains hr ((baseCover hr).normalized (comparisons hr) j).target).coordinates.domain)
variable (D E : Forget.Fibre.Patch (forget hr) (targetCurve hr j x))
local notation "T" => Forget.Fibre.Patch.transit D R₀ hx D₀ (atlas hr) (atlas hr₁) E

include hx

local notation "N" => toDisk hr i j x l hx D E

local notation "r" => verticalRead hr i j x l hx D E

theorem vertical_read_at (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 E.disk.r) (h : D.disk.point 0 = E.disk.point t) :
    axisR ((r) w) = t := by
  rw [verticalRead,axisR.apply_symm_apply,toDisk_at hr i j x l hx D E ha ht h]

theorem vertical_regular (hw : w ∈ (A).active x l) (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 E.disk.r) (h : D.disk.point 0 = E.disk.point t) :
    DifferentiableAt ℝ (r) w := by
  have hd := toDisk_deriv hr i j x l hx D E hw ha ht h
  exact (axisR.symm.hasFDerivAt.comp w
    (hd.comp w (coordinates_deriv D₀ x w)).snd).differentiableAt

theorem vertical_arrow (hw : w ∈ (A).active x l)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw))
    (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 E.disk.r) (h : D.disk.point 0 = E.disk.point t) :
    ∃ a : Arrow S₀, a.i = E.i ∧ a.j = I₀ ∧ E.a t ∈ a.branch.change.source ∧
      ∀ᶠ y in 𝓝 w, a.branch.change (E.a (axisR ((r) y))) = traceChart hr i j x l y := by
  obtain ⟨a,he,hj,hs,hg⟩ := D.return_arrow R₀ hx D₀ (atlas hr) (atlas hr₁) E S₀ ht h
  refine ⟨a,he,hj.trans hi,hs,?_⟩
  rw [ha] at hg
  have hr' := (vertical_regular hr i j x l hx D E hw ha ht h).continuousAt
  have hv := axisR.continuousAt.comp hr'
  have hv' : Tendsto (axisR ∘ (r)) (𝓝 w) (𝓝 t) :=
    (vertical_read_at hr i j x l hx D E ha ht h) ▸ hv
  filter_upwards [(coordinates_deriv D₀ x w).continuousAt.tendsto.eventually
    (toDisk_base hr i j x l hx D E hw hi hy hu ha),
    hv'.eventually (isOpen_ball.eventually_mem ht),
    (traceChart_continuous hr i j x l hw).tendsto.eventually hg] with y hy hm hg'
  rw [projection_coordinates] at hy
  change axisR ((r) y) ∈ ball (0 : ℂ) E.disk.r at hm
  have hc : (T) (traceChart hr i j x l y) = (q₀ x,axisR ((r) y)) := by
    refine Prod.ext hy ?_
    exact (axisR.apply_symm_apply _).symm
  rw [Function.comp_apply,Function.comp_apply,hc,E.sheet_at R₀ hx D₀ (atlas hr) (atlas hr₁)
    (ball_subset_closedBall hm)] at hg'
  exact hg'
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
