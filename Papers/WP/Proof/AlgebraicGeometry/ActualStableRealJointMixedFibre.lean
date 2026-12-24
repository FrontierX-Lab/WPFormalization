import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedAssembly

/-! The full scalar integral on the smooth fibre, including the base support condition. -/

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


theorem share_total (hx : (Dst).realWeight x ≠ 0) :
    (∑ r, ∫ y, chartShare hr r j x S k y * H.density k y) = ∫ y, H.density k y := by
  rw [← integral_finsetSum _ (fun r _ => H.share_integrable r k hx)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  by_cases hz : H.density k y = 0
  · rw [hz,mul_zero]
  have hw : S.weight k k (axisR y) ≠ 0 := left_ne_zero_of_mul hz
  rw [disk_unity hr j x S k y hx
    (S.weight_inner k (subset_tsupport (S.weight k k) hw)),one_mul]

def integral : ℝ := ∑ d, ∫ y, H.density d y

include H in
theorem integrable (hx : (Dst).realWeight x ≠ 0) :
    Integrable (coefficient (regular hr) D₀ U₀ V₀ β j x i a b) parameterMeasure :=
  (scan_sum (regular hr) D₀ U₀ V₀ β i j x a b
    (fun r => H.sheet_integrable i r hx) (H.sheet_summable i hx)).1

theorem column (hx : (Dst).realWeight x ≠ 0) :
    columnSum (regular hr) D₀ U₀ V₀ β j x a b = H.integral := by
  unfold columnSum integral
  have e := fun r => (scan_sum (regular hr) D₀ U₀ V₀ β r j x a b
    (fun l => H.sheet_integrable r l hx) (H.sheet_summable r hx)).2
  simp_rw [e,fun r => H.sheet_total r hx]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => H.share_total d hx

end Reading

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
