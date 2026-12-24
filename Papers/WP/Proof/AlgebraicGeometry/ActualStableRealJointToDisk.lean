import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAmbientBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMovingCurvature

/-! Coordinates of a real sheet in a moving disk on the actual joint atlas. -/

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

def toDisk : RealModel ee → Model dd × ℂ :=
  D.transit R₀ hx D₀ (atlas hr) (atlas hr₁) E ∘ (r₀)

local notation "N" => toDisk hr i j x l hx D E

theorem toDisk_at (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 E.disk.r) (h : D.disk.point 0 = E.disk.point t) :
    (N) (p₀) = (q₀ x,t) := by
  change (T) (traceChart hr i j x l w) = _
  rw [← ha]
  exact D.transit_at R₀ hx D₀ (atlas hr) (atlas hr₁) E ht h

theorem toDisk_deriv (hw : w ∈ (A).active x l) (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 E.disk.r) (h : D.disk.point 0 = E.disk.point t) :
    HasFDerivAt (N) ((fderiv ℝ (T) (D.a 0)).comp
      ((q).toContinuousLinearMap.comp ((U).deriv p₀))) p₀ := by
  have hc := D.transit_analytic R₀ hx D₀ (atlas hr) (atlas hr₁) E ht h
  rw [ha] at hc ⊢
  change AnalyticAt ℂ (T) ((r₀) (p₀)) at hc
  exact (hc.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp (p₀)
    (realLift_deriv hr i j x l hw)

theorem toDisk_base (hw : w ∈ (A).active x l)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw))
    (ha : D.a 0 = traceChart hr i j x l w) :
    ∀ᶠ p in 𝓝 (p₀), ((N) p).1 = q₀ (projection D₀ p) :=
  ambient_base hr i j x l hw D hx hi hy hu ha
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
