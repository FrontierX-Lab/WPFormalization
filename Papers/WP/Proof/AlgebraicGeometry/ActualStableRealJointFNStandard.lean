import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPower

/-! The actual top exterior power on interleaved Darboux coordinates, with factorial. -/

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

open ComplexEtale.Collision.FibrePatch
variable {d e : ℕ}

open ComplexEtale.Collision

def standard : (d : ℕ) → Alt d 2
  | 0 => 0
  | k + 1 => (standard k).compContinuousLinearMap (projection rfl) + area (d := k) rfl

theorem area_nil (h : e = d + 1) : actualRealContinuousWedge 2 2 (area h) (area h) = 0 := by
  unfold FibrePatch.area
  rw [actualRealContinuousWedge_compContinuousLinearMap,
    realAlternatingForm_eq_zero_of_finrank_lt (show Module.finrank ℝ (RealModel 1) < 2 + 2 by
      simp [RealModel])
      (actualRealContinuousWedge 2 2 (FibreCharts.orientation 1) (FibreCharts.orientation 1))]
  rfl

theorem standard_value (d : ℕ) :
    power (standard d) d (Pi.basisFun ℝ (Fin (2 * d))) = (d.factorial : ℝ) := by
  induction d with
  | zero =>
    rw [Nat.factorial_zero,Nat.cast_one]
    rfl
  | succ d ih =>
    let h : d + 1 = d + 1 := rfl
    have ht : power (standard d) d = (d.factorial : ℝ) • FibreCharts.orientation d :=
      (FibreCharts.top_tensor _).trans (by rw [ih])
    have ha : power (standard d) (d + 1) = 0 :=
      realAlternatingForm_eq_zero_of_finrank_lt (by simp [RealModel]) _
    have hu : (power (standard d) d).compContinuousLinearMap (projection h) =
        (d.factorial : ℝ) • (FibreCharts.orientation d).compContinuousLinearMap (projection h) := by
      rw [ht]
      exact ContinuousAlternatingMap.ext fun _ => rfl
    rw [standard, power_add_nil _ _ (area_nil h),power_pullback,ha,power_pullback,hu,
      map_smul,_root_.smul_apply]
    have hz : (0 : Alt d (2 * (d + 1))).compContinuousLinearMap (projection h) = 0 := rfl
    rw [hz,zero_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    change ((d : ℝ)+1) * ((d.factorial : ℝ) * actualRealContinuousWedge (2 * d) 2
      ((FibreCharts.orientation d).compContinuousLinearMap (projection h)) (area h)
        (adaptedBasis h)) = _
    rw [top_vertical h,area_unit,mul_one]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
