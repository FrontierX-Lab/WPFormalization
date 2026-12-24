import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarSchwarz

/-! Uniform control of the logarithmic density times area, including a bounded change of scale. -/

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

open Physical.Liouville

def collarPower (b t : ℝ) := 8 ^ b * t ^ (-2 * b)

theorem collar_power_bound {b t a : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (ha : 0 < a)
    (h : a ≤ 8 / t ^ 2) : a ^ b ≤ collarPower b t := by
  refine (Real.rpow_le_rpow ha.le h hb).trans_eq ?_
  rw [collarPower, div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_mul ht.le, Real.rpow_neg ht.le, Real.rpow_two]

theorem collar_power_integrable {b : ℝ} (hb : 1 / 2 < b) :
    IntegrableOn (collarPower b) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (show -2 * b < -1 by linarith) zero_lt_one).const_mul _

def collarMajorant (B t : ℝ) :=
  4 * collarPower (3 / 4) t + 4 * collarPower (5 / 4) t + B * collarPower 1 t

theorem collar_majorant_integrable (B : ℝ) :
    IntegrableOn (collarMajorant B) (Ioi 1) := by
  have h₁ := collar_power_integrable (show (1 : ℝ) / 2 < 3 / 4 by norm_num)
  have h₂ := collar_power_integrable (show (1 : ℝ) / 2 < 5 / 4 by norm_num)
  have h₃ := collar_power_integrable (show (1 : ℝ) / 2 < 1 by norm_num)
  exact ((h₁.const_mul 4).add (h₂.const_mul 4)).add (h₃.const_mul B)

theorem entropy_upper {a : ℝ} (ha : 0 < a) :
    |Real.log a| * a ≤ 4 * a ^ ((3 : ℝ) / 4) + 4 * a ^ ((5 : ℝ) / 4) := by
  rcases le_total 0 (Real.log a) with h | h
  · rw [abs_of_nonneg h]
    have hu := mul_le_mul_of_nonneg_right
      (Real.log_le_rpow_div ha.le (show (0 : ℝ) < 1 / 4 by norm_num)) ha.le
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [show (5 : ℝ) / 4 = 1 / 4 + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]
    linarith only [hu]
  rw [abs_of_nonpos h, ← Real.log_inv]
  have hu := mul_le_mul_of_nonneg_right
    (Real.log_le_rpow_div (inv_pos.mpr ha).le (show (0 : ℝ) < 1 / 4 by norm_num)) ha.le
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le] at hu
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rw [show (3 : ℝ) / 4 = -(1 / 4) + 1 by norm_num, Real.rpow_add ha, Real.rpow_one]
  linarith only [hu]

theorem collar_entropy {g : ℂ → ℂ} {z : ℂ} {t φ b B : ℝ} (ht : 0 < t)
    (hd : DifferentiableOn ℂ g (Metric.ball z t))
    (hi : ∀ w ∈ Metric.ball z t, 0 < (g w).im) (hp : PullMetric φ g z)
    (hb : ‖b‖ ≤ B) : ‖(φ - b) * Real.exp φ‖ ≤ collarMajorant B t := by
  have h := developing_area ht hd hi hp
  have ha := Real.exp_pos φ
  have h₁ := collar_power_bound (show (0 : ℝ) ≤ 3 / 4 by norm_num) ht ha h
  have h₂ := collar_power_bound (show (0 : ℝ) ≤ 5 / 4 by norm_num) ht ha h
  have h₃ := collar_power_bound zero_le_one ht ha h
  rw [Real.rpow_one] at h₃
  rw [norm_mul, Real.norm_of_nonneg ha.le]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) ha.le).trans ?_
  rw [add_mul, Real.norm_eq_abs]
  apply add_le_add _ (mul_le_mul hb h₃ ha.le ((norm_nonneg _).trans hb))
  have hu := entropy_upper ha
  rw [Real.log_exp] at hu
  exact hu.trans (add_le_add (by gcongr) (by gcongr))

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
