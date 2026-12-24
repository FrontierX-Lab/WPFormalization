import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSoftQuadratic

/-! One negative quadratic controls the exterior of a coordinate ball. -/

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

open Metric
variable {d : ℕ}

theorem quadratic_outside {r : ℝ} (hr : 0 < r) {p y : RealModel d}
    (hy : y ∉ closedBall p r) : quadratic p y ≤ -(r ^ 2) := by
  rw [quadratic,Finset.sum_neg_distrib,neg_le_neg_iff]
  by_contra! h
  apply hy
  rw [mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr.le).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  have ha := Finset.single_le_sum (f := fun j => (y j - p j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem exterior_quadratic (p : RealModel d) {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ q : RealModel d → ℝ, ContDiff ℝ ∞ q ∧ B < q p ∧
      (∀ y ∉ closedBall p r, q y + 1 ≤ -B) ∧
      ∀ x u v, planeTrace q u v x ≤ 0 := by
  let c := (2 * |B| + 3) / r ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  let q := fun y => (B + 1) + c * quadratic p y
  refine ⟨q,contDiff_const.add (contDiff_const.mul (quadratic_smooth p)),?_,?_,?_⟩
  · simp [q,quadratic]
  · intro y hy
    have he : c * r ^ 2 = 2 * |B| + 3 := div_mul_cancel₀ _ (by positivity)
    have ha := mul_le_mul_of_nonneg_left (quadratic_outside hr hy) hc
    unfold q
    linarith [le_abs_self B]
  intro x u v
  unfold q
  rw [planeTrace_add contDiffAt_const (quadratic_smooth p).contDiffAt]
  have hz : planeTrace (fun _ : RealModel d => B + 1) u v x = 0 := by
    unfold planeTrace dir
    simp
  rw [hz,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos hc (quadratic_trace p u v x)

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
