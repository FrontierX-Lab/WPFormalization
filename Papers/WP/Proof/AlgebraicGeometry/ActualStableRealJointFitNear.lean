import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLocalRead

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

theorem fits_near (hw : w ∈ matched hr i j x l S k) :
    ∃ U ∈ 𝓝 w, ∃ r, fits hr i j x l S k (U ∩ (A).active x l) r := by
  obtain ⟨r,a,hi,hj,he⟩ := local_read hr i j x l S k hw
  obtain ⟨U,hU,ho,hw'⟩ := _root_.mem_nhds_iff.mp he
  have ht : ∀ t ∈ U, (realDiagram S₀).arrow a ((P₀).param k (axisR (r t))) =
      (A).slice x l t := fun _ h => (hU h).2.1
  refine ⟨U,ho.mem_nhds hw',r,?_,?_⟩
  · intro y hy z hz hh
    apply (A).slice_injective x l hy.2 hz.2
    rw [← ht y hy.1,← ht z hz.1,hh]
  intro t h
  obtain ⟨hm,hd,hp⟩ := (hU h.1).2.2 h.2
  refine ⟨hd,hp,h.2,hm,fun β => ?_⟩
  exact (P₀).slice_pull β k I₀ a hi hj ((A).slice x l) r t hd (hU h.1).1
    ((ho.eventually_mem h.1).mono (fun y hy => ht y hy))

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem matched_active : matched hr i j x l S k ⊆ (A).active x l := by
  rintro t ⟨ht,_⟩
  exact ht
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
