import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPortionSeries
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSheetIntegral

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

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem portion_norm_eq (w : RealModel 1) :
    (∑ d, ‖portionDensity hr i j x l S d β w‖) = ‖(A).integrand β x l w‖ := by
  by_cases h : w ∈ (A).active x l
  · simp only [portionDensity,dite_eq_left h,norm_mul,Real.norm_of_nonneg (S.portion_nonneg _ _),
      ← Finset.sum_mul,S.portion_sum _ (position_over hr i j x ⟨(l,w),h⟩),one_mul]
  simp [portionDensity,h,Blocks.integrand]

include S in
theorem assemble_absolute (hx : (Dst).realWeight x ≠ 0) :
    absolutely hr i j x β := by
  constructor
  · intro a
    have he : (A).integrand β x a = fun w => ∑ d, portionDensity hr i j x a S d β w :=
      funext fun w => (portion_sum hr i j x a S β w).symm
    rw [he]
    exact integrable_finsetSum _ fun d _ => portion_integrable hr i j x a S d β hx
  · have hh := hasSum_sum (s := Finset.univ) (fun d _ =>
      portion_norm_series hr i j x S d β hx)
    have he : ∀ a, (∫ w, ‖(A).integrand β x a w‖) =
        ∑ d, ∫ w, ‖portionDensity hr i j x a S d β w‖ := by
      intro a
      simp_rw [← portion_norm_eq hr i j x a S β]
      exact integral_finsetSum _ fun d _ => (portion_integrable hr i j x a S d β hx).norm
    simp_rw [he]
    exact hh.summable

theorem assemble_read (hx : (Dst).realWeight x ≠ 0) :
    readSource hr i j x β = ∑ d, ∫ y, chartShare hr i j x S d y *
      (P₀).realRead β d y := by
  have hh := hasSum_sum (s := Finset.univ) (fun d _ => portion_series hr i j x S d β hx)
  unfold readSource
  have he : ∀ a, (∫ w, (A).integrand β x a w) =
      ∑ d, ∫ w, portionDensity hr i j x a S d β w := by
    intro a
    simp_rw [← portion_sum hr i j x a S β]
    exact integral_finsetSum _ fun d _ => portion_integrable hr i j x a S d β hx
  simp_rw [he]
  exact hh.tsum_eq
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
