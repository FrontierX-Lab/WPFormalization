import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMatchedSlice

/-! Local single-valued changes of variables into a given disk of the compact curve. -/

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


open Metric


variable (S : Forget.Fibre.System (forget hr) (targetCurve hr j x)) (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]

theorem local_read (hw : w ∈ matched hr i j x l S k) :
    ∃ (r : RealModel 1 → RealModel 1) (a : Arrow S₀),
      a.i = (P₀).index k ∧ a.j = I₀ ∧
      ∀ᶠ t in 𝓝 w, (P₀).param k (axisR (r t)) ∈ (realDiagram S₀).overlap a ∧
        (realDiagram S₀).arrow a ((P₀).param k (axisR (r t))) = (A).slice x l t ∧
        ∀ ht : t ∈ (A).active x l, matchesDisk hr i j x l S k t ht (r t) ∧
          DifferentiableAt ℝ r t ∧ 0 ≤ (fderiv ℝ r t).det := by
  obtain ⟨hw,v,hv,hy⟩ := hw
  have h₀ := ball_subset_ball (K₀).small_lt.le hv
  obtain ⟨b,a,hi,hj,hb,he⟩ := trace_read hr i j x l (S.patch k) hw h₀ hy
  let r := readout hr i j x l b
  refine ⟨r,a,hi,hj,?_⟩
  have hm := he.self_of_nhds.1.continuousAt.comp (traceChart_continuous hr i j x l hw)
  have ht : Tendsto (b ∘ traceChart hr i j x l) (𝓝 w) (𝓝 (axisR v)) := hb ▸ hm
  filter_upwards [he,ht.eventually (isOpen_ball.eventually_mem hv)] with t H ht
  have hy' : axisR (r t) = b (traceChart hr i j x l t) := axisR.apply_symm_apply _
  rw [hy']
  refine ⟨?_,?_,fun hu => ?_⟩
  · change q ((q).symm ((S.patch k).a _)) ∈ a.branch.change.source
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact H.2.2.1
  · change (q).symm (a.branch.change (q ((q).symm ((S.patch k).a _)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,H.2.2.2.1]
    exact (q).symm_apply_apply _
  refine ⟨?_,readout_nonneg hr i j x l hu H.1⟩
  unfold matchesDisk
  rw [hy']
  exact ⟨ht,H.2.2.2.2 hu⟩
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
