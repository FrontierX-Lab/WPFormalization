import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreScale

/-! Absolute comparison of the log-log density with a radial integrable majorant. -/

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


theorem collar_ratio {t b B : ℝ} (ht : 0 < t) (hb : ‖b - 2 * Real.log t‖ ≤ B) :
    ‖b‖ / t ^ 2 ≤ collarMajorant B t := by
  let a := 1 / t ^ 2
  have ha : 0 < a := by unfold a; positivity
  have h : a ≤ 8 / t ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h₁ := collar_power_bound (show (0 : ℝ) ≤ 3 / 4 by norm_num) ht ha h
  have h₂ := collar_power_bound (show (0 : ℝ) ≤ 5 / 4 by norm_num) ht ha h
  have h₃ := collar_power_bound zero_le_one ht ha h
  rw [Real.rpow_one] at h₃
  have hv : ‖b‖ ≤ |Real.log a| + B := by
    have he : Real.log a = -(2 * Real.log t) := by
      unfold a
      rw [Real.log_div one_ne_zero (pow_ne_zero _ ht.ne'),
        Real.log_one, Real.log_pow]
      push_cast
      ring
    rw [he, abs_neg, ← Real.norm_eq_abs]
    refine le_trans ?_ (add_le_add le_rfl hb)
    have hi := norm_add_le (2 * Real.log t) (b - 2 * Real.log t)
    rwa [show 2 * Real.log t + (b - 2 * Real.log t) = b by ring] at hi
  rw [show ‖b‖ / t ^ 2 = ‖b‖ * a by unfold a; ring]
  refine (mul_le_mul_of_nonneg_right hv ha.le).trans ?_
  rw [add_mul]
  exact add_le_add ((entropy_upper ha).trans (add_le_add (by gcongr) (by gcongr)))
    (mul_le_mul_of_nonneg_left h₃ ((norm_nonneg _).trans hb))

theorem radial_bound {z : ℂ} {r v B K : ℝ} (hz : z ≠ 0) (ht : Real.log ‖z‖ < 0)
    (hb : ‖r - 2 * Real.log (Real.log ‖z‖)‖ ≤ B) (hv : ‖radialScale z * v‖ ≤ K) :
    ‖v * r‖ ≤ K * radialCap B z := by
  have hm := collar_ratio (b := r) (B := B) (neg_pos.mpr ht)
    (by rw [Real.log_neg_eq_log]; exact hb)
  have h := mul_le_mul hv hm (by positivity) ((norm_nonneg _).trans hv)
  rw [norm_mul, radialScale, Real.norm_of_nonneg (sq_nonneg _), mul_pow,
    neg_sq] at h
  have hp := norm_pos_iff.mpr hz
  rw [radialCap, ← mul_div_assoc, le_div_iff₀ (by positivity), norm_mul]
  refine le_trans (le_of_eq ?_) h
  field_simp [ht.ne]

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
