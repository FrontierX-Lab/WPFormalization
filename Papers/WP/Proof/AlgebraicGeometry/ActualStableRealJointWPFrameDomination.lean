import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFrameEnergy

/-! The chart Jacobian dominates the unscaled energy, even at multiple crossings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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

namespace Poincare.Patch

variable {d : ℕ} {S : Set (RealModel d)}
local notation "E" => RealModel d

theorem frame_domination (B C D : ℝ) :
    ∃ L : ℝ, ∀ (P : Patch S) (x : E), x ∈ S → ∀ T : E →L[ℝ] ℝ,
      ‖T.comp (P.frame x)‖ ≤ B → ‖(P.deriv x).toContinuousLinearMap‖ ≤ C →
      ‖(P.deriv x).symm.toContinuousLinearMap‖ ≤ D →
      ‖T‖ ^ 2 ≤ L * |(fderiv ℝ P.auxiliary x).det| := by
  let r := D * ‖(complexify d).toContinuousLinearMap‖
  obtain ⟨M, hm⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) r).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  let E₀ := (B * (‖(complexify d).symm.toContinuousLinearMap‖ * (3 ^ d * C))) ^ 2
  refine ⟨M * E₀, ?_⟩
  intro P x hx T hb hc hd
  let A := (P.deriv x).symm.toContinuousLinearMap.comp (complexify d).toContinuousLinearMap
  have ha : |A.det| ≤ M := by
    rw [← Real.norm_eq_abs]
    apply hm
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hT : ‖T‖ ^ 2 * |(P.frame x).det| ≤ M * E₀ := by
    rw [P.frame_jacobian, abs_mul, mul_left_comm]
    exact mul_le_mul ha (P.energy_bound hx T hb hc) (by positivity)
      ((abs_nonneg _).trans ha)
  simpa only [mul_assoc, P.det hx, mul_one] using
    mul_le_mul_of_nonneg_right hT (abs_nonneg (fderiv ℝ P.auxiliary x).det)

end Poincare.Patch

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
