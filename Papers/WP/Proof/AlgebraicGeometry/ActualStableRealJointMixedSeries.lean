import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedSums
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedIntegral

/-! Absolute and signed sums over the sheets meeting a fixed disk. -/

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

include H in
theorem piece_summable (hx : (Dst).realWeight x ≠ 0) :
    Summable fun m => ∫ w in (T).piece m, ‖portion hr i j x l S k β a b w‖ := by
  simp_rw [H.portion_absolute]
  exact (H.sum_output_norm i k hx).summable.prod_factor l

theorem piece_support :
    Function.support (portion hr i j x l S k β a b) ⊆ ⋃ m, (T).piece m :=
  (Mixed.portion_support hr i j x l S k β a b).trans (T).cover

include H in
theorem portion_integrable (hx : (Dst).realWeight x ≠ 0) :
    Integrable (portion hr i j x l S k β a b) := by
  have hi := integrableOn_iUnion_of_summable_integral_norm
    (fun m => H.on_piece i l k m) (H.piece_summable i l k hx)
  have hm := hi.integrable_indicator (MeasurableSet.iUnion (T).measurable)
  rwa [Set.indicator_eq_self.2 (piece_support i l k (β := β) (a := a) (b := b))] at hm

theorem piece_sum (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun m => ∫ y, H.output i l k m y) (∫ w, portion hr i j x l S k β a b w) := by
  have hs := hasSum_integral_iUnion (T).measurable (T).disjoint
    (H.portion_integrable i l k hx).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => Classical.byContradiction fun h =>
        hw (piece_support i l k (β := β) (a := a) (b := b) h))] at hs
  simp_rw [H.portion_integral] at hs
  exact hs

theorem piece_norm_sum (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun m => ∫ y, ‖H.output i l k m y‖)
      (∫ w, ‖portion hr i j x l S k β a b w‖) := by
  have hs := hasSum_integral_iUnion (T).measurable (T).disjoint
    (H.portion_integrable i l k hx).norm.integrableOn
  have hz : ∀ w ∉ ⋃ m, (T).piece m, ‖portion hr i j x l S k β a b w‖ = 0 := by
    intro w hw
    rw [show portion hr i j x l S k β a b w = 0 from
      Classical.byContradiction fun h =>
        hw (piece_support i l k (β := β) (a := a) (b := b) h),norm_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hs
  simp_rw [H.portion_absolute] at hs
  exact hs

theorem portion_series (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun r => ∫ w, portion hr i j x r S k β a b w)
      (∫ y, chartShare hr i j x S k y * H.density k y) :=
  (H.sum_output i k hx).prod_fiberwise fun r => H.piece_sum i r k hx

theorem portion_norm_series (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun r => ∫ w, ‖portion hr i j x r S k β a b w‖)
      (∫ y, chartShare hr i j x S k y * ‖H.density k y‖) :=
  (H.sum_output_norm i k hx).prod_fiberwise fun r =>
    H.piece_norm_sum i r k hx
end Reading

end Mixed

end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
