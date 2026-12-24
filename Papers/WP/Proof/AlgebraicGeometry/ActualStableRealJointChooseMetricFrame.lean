import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMetricFrame

/-! Choose a frame for an arbitrary metric at the forgotten mark. -/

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
variable (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)
local notation "E" => Forget.Fibre.System.patch S k
local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
include hx

open Moving.FibreIntegral.Relative

local notation "ε" => Pi.basisFun ℝ (Fin 2)
variable (μ : SourceMetric hr)

local notation "V" => pulledTwo (F := MarkedMap.map T₀) D₀ U₀ V₀ i j x
  (OpenComplexLineConnection.curvature (Pieces.chern S₀ 0 μ)) l w

local notation "T" => refineSlice hr i j x l S k

variable {A₁ : Curvature (movingCover S hx)}

theorem choose_metric_frame (hA : S.Framed R₀ hx D₀ (atlas hr) (atlas hr₁) μ A₁)
    (m : ℕ) (hw : w ∈ (T).piece m) :
    ∃ (R : RealModel ee →L[ℝ] Model dd × ℂ) (L : RealModel 1 →L[ℝ] RealModel 1),
      (∀ a, (R (Collision.FibrePatch.horizontal D₀ a)).1 = along R₀ (Dst).target x a) ∧
      (∀ a, R (Collision.FibrePatch.vertical D₀ a) = ver (Model dd) (axisR (L (ε a)))) ∧
      L.det = (fderiv ℝ ((T).read m) w).det ∧
      (V) =
        (A₁.form k (q₀ x,axisR ((T).read m w))).compContinuousLinearMap R := by
  obtain ⟨ha,hm,ht⟩ := (((T).valid m).2 w hw).2.2
  obtain ⟨D,h₀,hi,hy,hu,hz⟩ := Forget.Fibre.Patch.through hr (forget hr)
    (targetCurve hr j x) D₀ (atlas hr) (atlas hr₁) I₀
    (traceChart_mem hr i j x l ha) (traceIso hr i j x l ha)
  have hb := ball_subset_ball (K₀).small_lt.le hm.1
  have hc : D.disk.point 0 = (K₀).point (axisR ((T).read m w)) := h₀.trans hm.2.symm
  exact ⟨_,_,horizontal_frame hr i j x l hx D S k ha hi hy hu hz hb hc,
    vertical_frame hr i j x l hx D S k ha hi hy hu hz hb hc,
    vertical_det hr i j x l hx D S k ha hi hy hu hz hb hc _ ht,
    metric_frame hr i j x l hx D S k μ hA ha hi hz hb hc⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
