import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceSeries

/-! Reassemble the countable disjoint pieces on the real parameter plane. -/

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


variable (v : RealModel 1)
variable (B : Forget.Fibre.Lift hr (targetCurve hr j x))
local notation "T" => refineSlice hr i j x l S k

variable (β : (realDiagram (arrows hr)).forms 2)

local notation "Dens" => Moving.FibreIntegral.Plane.Parametrization.realRead P₀ β k

theorem piece_norm_sum (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun m => ∫ y, ‖(T).output m β y‖)
      (∫ w, ‖portionDensity hr i j x l S k β w‖) := by
  have hs := hasSum_integral_iUnion (T).measurable (T).disjoint
    (portion_integrable hr i j x l S k β hx).norm.integrableOn
  have hz : ∀ w ∉ ⋃ m, (T).piece m, ‖portionDensity hr i j x l S k β w‖ = 0 := by
    intro w hw
    rw [show portionDensity hr i j x l S k β w = 0 from
      Classical.byContradiction fun h => hw (piece_support hr i j x l S k β h),norm_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hs
  simp_rw [Refinement.portion_absolute] at hs
  exact hs

theorem portion_series (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun a => ∫ w, portionDensity hr i j x a S k β w)
      (∫ y, chartShare hr i j x S k y * Dens y) :=
  (sum_output hr i j x S k β hx).prod_fiberwise fun a => piece_sum hr i j x a S k β hx

theorem portion_norm_series (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun a => ∫ w, ‖portionDensity hr i j x a S k β w‖)
      (∫ y, chartShare hr i j x S k y * ‖Dens y‖) :=
  (sum_output_norm hr i j x S k β hx).prod_fiberwise fun a =>
    piece_norm_sum hr i j x a S k β hx
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
