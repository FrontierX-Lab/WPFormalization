import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftBarrier

/-! Negative quadratic barriers in the real atlas model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g₁ : E → ℝ} {x : E}

theorem negative_square (l : E →L[ℝ] ℝ) (a : ℝ) (u v : E) :
    planeTrace (fun y => -(l y - a) ^ 2) u v x ≤ 0 := by
  let φ := fun y => -(l y - a) ^ 2
  have h (w : E) : dir w φ = fun y => -(2 * (l y - a) * l w) := by
    funext y
    unfold φ
    change fderiv ℝ (-(fun z => (l z - a) ^ 2)) y w = _
    rw [(((l.hasFDerivAt.sub_const a).pow 2).neg).fderiv]
    simp
  have hh (w : E) : dir w (dir w φ) x = -(2 * l w * l w) := by
    rw [h]
    change fderiv ℝ (-(fun z => 2 * (l z - a) * l w)) x w = _
    rw [((((l.hasFDerivAt.sub_const a).const_mul 2).mul_const (l w)).neg).fderiv]
    simp
    ring
  change dir u (dir u φ) x + dir v (dir v φ) x ≤ 0
  rw [hh,hh]
  nlinarith [sq_nonneg (l u),sq_nonneg (l v)]

variable {d : ℕ}

def quadratic (p y : RealModel d) : ℝ := ∑ i, -(y i - p i) ^ 2

theorem quadratic_smooth (p : RealModel d) : ContDiff ℝ ∞ (quadratic p) := by
  unfold quadratic
  fun_prop

set_option maxHeartbeats 600000 in
-- The sum uses the underlying real coordinate projections of the model.
theorem quadratic_trace (p u v x : RealModel d) : planeTrace (quadratic p) u v x ≤ 0 := by
  classical
  unfold quadratic
  induction (Finset.univ : Finset (Fin (2 * d))) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold planeTrace dir
    simp
  | @insert i s hi ih =>
    have he : (fun y : RealModel d => ∑ j ∈ insert i s, -(y j - p j) ^ 2) =
        fun y => -(y i - p i) ^ 2 + 1 * ∑ j ∈ s, -(y j - p j) ^ 2 := by
      funext y
      rw [Finset.sum_insert hi,one_mul]
    rw [he,planeTrace_add (by fun_prop) (by fun_prop),one_mul]
    refine add_nonpos ?_ ih
    exact negative_square (x := x) (ContinuousLinearMap.proj i) (p i) u v

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
