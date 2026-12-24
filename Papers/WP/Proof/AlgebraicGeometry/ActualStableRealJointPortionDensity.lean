import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPieceRead

/-! The disk portion of a slice density on a measurable injective piece. -/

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


open Classical in
def portionDensity (β : (realDiagram S₀).forms 2) (t : RealModel 1) :=
  if h : t ∈ (A).active x l then
    S.portion k (position hr i j x ⟨(l,t),h⟩) * (A).integrand β x l t
  else 0

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem portion_sum (β : (realDiagram S₀).forms 2) (t : RealModel 1) :
    (∑ d, portionDensity hr i j x l S d β t) = (A).integrand β x l t := by
  by_cases h : t ∈ (A).active x l
  · simp only [portionDensity,dite_eq_left h,← Finset.sum_mul,S.portion_sum _
      (position_over hr i j x ⟨(l,t),h⟩),one_mul]
  simp [portionDensity,h,Blocks.integrand]

omit [Smooth (targetCurve hr j x).prestable.projection] in
theorem portion_support (β : (realDiagram S₀).forms 2) :
    Function.support (portionDensity hr i j x l S k β) ⊆ matched hr i j x l S k := by
  intro t ht
  change portionDensity hr i j x l S k β t ≠ 0 at ht
  unfold portionDensity at ht
  split at ht
  · rename_i h
    obtain ⟨v,hv,he⟩ := S.portion_support k (left_ne_zero_of_mul ht)
    refine ⟨h,axisR.symm v,?_⟩
    rw [matchesDisk,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hv,he⟩
  exact (ht rfl).elim

namespace Refinement

variable {hr i j x l S k} (T : Refinement hr i j x l S k) (m : ℕ)

theorem amount_nonneg (v : RealModel 1) : 0 ≤ T.amount m v := by
  by_cases hv : v ∈ T.read m '' T.piece m
  · obtain ⟨t,ht,rfl⟩ := hv
    rw [T.amount_at m ht]
    exact (Src).nonneg _
  rw [T.amount_zero m hv]

end Refinement
end Drop


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
