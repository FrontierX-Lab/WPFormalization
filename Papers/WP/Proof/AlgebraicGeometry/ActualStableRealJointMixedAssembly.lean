import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedSeries

/-! Assembly across all disks, with absolute convergence of the sheet sum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} {hr : 2 < 2 * g + n}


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


variable (i : Fin (Drop.finite hr).choose) {j : Fin (finite_base hr).choose}
local notation "Src" => FiniteCover.normalized S₀ V₀ i
local notation "Dst" => FiniteCover.normalized R₀ U₀ j
local notation "F₀" => MarkedMap.map (markedProjection hr)


local notation "A" => sheets hr i j

variable {x : RealModel (WP.dimension g n)}


local notation "B₀" =>
  Pieces.curve (domains hr) (Cutoff.target Dst) (complexify (WP.dimension g n) x)
local notation "G₀" => forget hr
local notation "I₀" => Cutoff.target Src

variable (l : (sheets hr i j).Item) {w z : RealModel 1}


open Metric


variable {S : Forget.Fibre.System (forget hr) (targetCurve hr j x)} (k : Fin S.size)

local notation "K₀" => Forget.Fibre.System.disk S k
local notation "P₀" => Forget.Fibre.System.charts S S₀
variable [Smooth (targetCurve hr j x).prestable.projection]


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "R₁" => refineSlice hr i j x l S k


namespace Mixed

variable {β : (realDiagram (arrows hr)).forms 4} {a b : Fin (2 * WP.dimension g n)}

local notation "f₀" => sheet (regular hr) D₀ U₀ V₀ β i j x a b l

namespace Reading

variable (H : Reading hr j x S β a b)

local notation "T" => refineSlice hr i j x l S k


omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem all_portions (w : RealModel 1) :
    (∑ d, portion hr i j x l S d β a b w) = f₀ w := by
  by_cases h : w ∈ (A).active x l
  · simp only [portion,dite_eq_left h,← Finset.sum_mul,S.portion_sum _
      (position_over hr i j x ⟨(l,w),h⟩),one_mul]
  simp [portion,h,sheet_zero (regular hr) D₀ U₀ V₀ β i j x a b l w h]

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem all_norms (w : RealModel 1) :
    (∑ d, ‖portion hr i j x l S d β a b w‖) = ‖f₀ w‖ := by
  by_cases h : w ∈ (A).active x l
  · simp only [portion,dite_eq_left h,norm_mul,Real.norm_of_nonneg (S.portion_nonneg _ _),
      ← Finset.sum_mul,S.portion_sum _ (position_over hr i j x ⟨(l,w),h⟩),one_mul]
  simp [portion,h,sheet_zero (regular hr) D₀ U₀ V₀ β i j x a b l w h]

include H in
theorem sheet_integrable (hx : (Dst).realWeight x ≠ 0) :
    Integrable (sheet (regular hr) D₀ U₀ V₀ β i j x a b l) := by
  have he : f₀ = fun w => ∑ d, portion hr i j x l S d β a b w :=
    funext fun w => (all_portions i l w).symm
  rw [he]
  exact integrable_finsetSum _ fun d _ => H.portion_integrable i l d hx

include H in
theorem sheet_summable (hx : (Dst).realWeight x ≠ 0) :
    Summable fun r => ∫ w, ‖sheet (regular hr) D₀ U₀ V₀ β i j x a b r w‖ := by
  have hh := hasSum_sum (s := Finset.univ) (fun d _ => H.portion_norm_series i d hx)
  have he : ∀ r, (∫ w, ‖sheet (regular hr) D₀ U₀ V₀ β i j x a b r w‖) =
      ∑ d, ∫ w, ‖portion hr i j x r S d β a b w‖ := by
    intro r
    simp_rw [← all_norms i r (S := S)]
    exact integral_finsetSum _ fun d _ => (H.portion_integrable i r d hx).norm
  simp_rw [he]
  exact hh.summable

theorem sheet_total (hx : (Dst).realWeight x ≠ 0) :
    (∑' r, ∫ w, sheet (regular hr) D₀ U₀ V₀ β i j x a b r w) =
      ∑ d, ∫ y, chartShare hr i j x S d y * H.density d y := by
  have hh := hasSum_sum (s := Finset.univ) (fun d _ => H.portion_series i d hx)
  have he : ∀ r, (∫ w, sheet (regular hr) D₀ U₀ V₀ β i j x a b r w) =
      ∑ d, ∫ w, portion hr i j x r S d β a b w := by
    intro r
    simp_rw [← all_portions i r (S := S)]
    exact integral_finsetSum _ fun d _ => H.portion_integrable i r d hx
  simp_rw [he]
  exact hh.tsum_eq

end Reading

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
