import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDiskUnity
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreWeightBound

/-! Sum the transported density and its absolute value on each of the original source charts. -/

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

theorem share_measurable (p : (A).Item × ℕ) :
    Measurable (fun y => partWeight hr i j x S k y p) :=
  (refineSlice hr i j x p.1 S k).amount_measurable p.2

theorem share_integrable (hx : (Dst).realWeight x ≠ 0) :
    Integrable (fun y => chartShare hr i j x S k y * Dens y) :=
  split_bound (fun p y => partWeight hr i j x S k y p) Dens
    (fun p y => part_nonneg hr i j x S k y p) (share_measurable hr i j x S k)
    (fun y => chartShare_le hr i j x S k y hx) ((P₀).integrable_realRead β k)

theorem sum_output (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun p : (A).Item × ℕ => ∫ y, (refineSlice hr i j x p.1 S k).output p.2 β y)
      (∫ y, chartShare hr i j x S k y * Dens y) :=
  split_sum (fun p y => partWeight hr i j x S k y p) Dens
    (fun p y => part_nonneg hr i j x S k y p) (share_measurable hr i j x S k)
    (fun y => summable_part hr i j x S k y hx) (fun y => chartShare_le hr i j x S k y hx)
    ((P₀).integrable_realRead β k)

theorem sum_output_norm (hx : (Dst).realWeight x ≠ 0) :
    HasSum (fun p : (A).Item × ℕ => ∫ y, ‖(refineSlice hr i j x p.1 S k).output p.2 β y‖)
      (∫ y, chartShare hr i j x S k y * ‖Dens y‖) := by
  simp_rw [Refinement.output_norm]
  exact split_sum (fun p y => partWeight hr i j x S k y p) (fun y => ‖Dens y‖)
    (fun p y => part_nonneg hr i j x S k y p) (share_measurable hr i j x S k)
    (fun y => summable_part hr i j x S k y hx) (fun y => chartShare_le hr i j x S k y hx)
    ((P₀).integrable_realRead β k).norm
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
