import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAreaPull
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointVerticalArrow
/-! Determine the vertical determinant from the actual invariant two-form tests. -/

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

local notation "dd" => WP.dimension g n
local notation "ee" => WP.dimension g (n + 1)
local notation "p₀" => coordinates D₀ (x,w)
local notation "U" => Blocks.part A l


local notation "r₀" => realLift hr i j l


open Metric Moving Moving.FibreIntegral
variable [Smooth (targetCurve hr j x).prestable.projection]
variable (hx : complexify (WP.dimension g n) x ∈
  (domains hr ((baseCover hr).normalized (comparisons hr) j).target).coordinates.domain)
variable (D : Forget.Fibre.Patch (forget hr) (targetCurve hr j x))
    (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)
local notation "E" => Forget.Fibre.System.patch S k
local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
local notation "N" => toDisk hr i j x l hx D E
local notation "r" => verticalRead hr i j x l hx D E
include hx

theorem vertical_test (hw : w ∈ (A).active x l)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw))
    (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 (K₀).r) (h : D.disk.point 0 = (K₀).point t)
    (β : (realDiagram S₀).forms 2) :
    (A).pull β x l w =
      (fderiv ℝ (r) w).det * (P₀).pull β k t ![1,Complex.I] := by
  obtain ⟨a,h₁,h₂,hs,hg⟩ := vertical_arrow hr i j x l hx D E hw hi hy hu ha ht h
  have hv := vertical_read_at hr i j x l hx D E ha ht h
  have hd := vertical_regular hr i j x l hx D E hw ha ht h
  rw [← hv]
  apply (P₀).slice_pull β k I₀ a h₁ h₂ ((A).slice x l) (r) w hd
  · change q ((q).symm ((E).a (axisR ((r) w)))) ∈ a.branch.change.source
    rw [ContinuousLinearEquiv.apply_symm_apply,hv]
    exact hs
  · filter_upwards [hg] with y hy'
    change (q).symm (a.branch.change (q ((q).symm ((E).a (axisR ((r) y)))))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,hy']
    exact (q).symm_apply_apply _

theorem vertical_det (hw : w ∈ (A).active x l)
    (hi : D.i = I₀) (hy : D.x = Y₀) (hu : HEq D.u (traceIso hr i j x l hw))
    (ha : D.a 0 = traceChart hr i j x l w)
    {t : ℂ} (ht : t ∈ ball 0 (K₀).r) (h : D.disk.point 0 = (K₀).point t)
    (L : RealModel 1 →L[ℝ] RealModel 1)
    (hL : ∀ β : (realDiagram S₀).forms 2, (A).pull β x l w =
      L.det * (P₀).pull β k t ![1,Complex.I]) :
    (fderiv ℝ (r) w).det = L.det := by
  obtain ⟨β,hβ⟩ := S.detecting_pull k S₀ ht
  exact mul_right_cancel₀ hβ ((vertical_test hr i j x l hx D S k hw hi hy hu ha ht h β).symm.trans
    (hL β))
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
