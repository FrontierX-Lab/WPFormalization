import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSliceRefine

/-! The measurable source weight transported to a disk and extended by zero. -/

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

namespace Refinement

variable {hr i j x l S k} (T : Refinement hr i j x l S k) (m : ℕ)

theorem has_deriv : ∀ t ∈ T.piece m, HasFDerivWithinAt (T.read m)
    (fderiv ℝ (T.read m) t) (T.piece m) t :=
  fun t ht => ((T.valid m).2 t ht).1.hasFDerivAt.hasFDerivWithinAt

theorem embeds : MeasurableEmbedding ((T.piece m).domRestrict (T.read m)) :=
  measurableEmbedding_of_fderivWithin (T.measurable m) (T.has_deriv m) (T.valid m).1

def localWeight (w : T.piece m) := (Src).realWeight ((A).slice x l w.val)

def amount : RealModel 1 → ℝ :=
  Function.extend ((T.piece m).domRestrict (T.read m)) (T.localWeight m) (fun _ => 0)

theorem amount_at (hw : w ∈ T.piece m) :
    T.amount m (T.read m w) = (Src).realWeight ((A).slice x l w) :=
  (T.embeds m).injective.extend_apply (T.localWeight m) _ ⟨w,hw⟩

theorem amount_zero (hv : w ∉ T.read m '' T.piece m) : T.amount m w = 0 := by
  apply Function.extend_apply'
  rintro ⟨a,ha⟩
  exact hv ⟨a.val,a.property,ha⟩

theorem amount_measurable : Measurable (T.amount m) := by
  have hm : Measurable (fun w : RealModel 1 => coordinates D₀ (x,w)) :=
    (coordinates_preserving D₀).measurable.comp (measurable_const.prodMk measurable_id)
  have hs : Measurable ((A).slice x l) := ((A).part l).measurable_fn.comp hm
  exact (T.embeds m).measurable_extend
    ((Src).smoothReal.continuous.measurable.comp (hs.comp measurable_subtype_coe))
    measurable_const

end Refinement
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
