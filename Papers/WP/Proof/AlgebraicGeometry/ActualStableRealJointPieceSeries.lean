import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskSums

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

theorem piece_summable (hx : (Dst).realWeight x ≠ 0) :
    Summable fun m => ∫ w in (T).piece m, ‖portionDensity hr i j x l S k β w‖ := by
  simp_rw [Refinement.portion_absolute]
  exact (sum_output_norm hr i j x S k β hx).summable.prod_factor l

theorem piece_support :
    Function.support (portionDensity hr i j x l S k β) ⊆ ⋃ m, (T).piece m :=
  (portion_support hr i j x l S k β).trans (T).cover

theorem portion_integrable (hx : (Dst).realWeight x ≠ 0) :
    Integrable (portionDensity hr i j x l S k β) := by
  have hi := integrableOn_iUnion_of_summable_integral_norm
    (fun m => (T).portion_integrable m β) (piece_summable hr i j x l S k β hx)
  have hm := hi.integrable_indicator (MeasurableSet.iUnion (T).measurable)
  rwa [Set.indicator_eq_self.2 (piece_support hr i j x l S k β)] at hm

theorem piece_sum (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun m => ∫ y, (T).output m β y) (∫ w, portionDensity hr i j x l S k β w) := by
  have hs := hasSum_integral_iUnion (T).measurable (T).disjoint
    (portion_integrable hr i j x l S k β hx).integrableOn
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw => Classical.byContradiction fun h => hw (piece_support hr i j x l S k β h))] at hs
  simp_rw [Refinement.portion_integral] at hs
  exact hs
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
