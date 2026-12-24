import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCapPole
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTriangle

/-! Split the flux across a physical level into its two oriented endpoint terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



def directionalVolume (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) (t : ℝ) :=
  deriv (fun z : ℝ => liouville (Q + t • T + z • realModelOneWedge ξ η)) 0

theorem direction_continuous (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    Continuous (directionalVolume Q T η ξ) := by
  unfold directionalVolume
  simp_rw [radial_derivative]
  exact continuous_finsetSum _ fun i _ => (slot_smooth i).continuous.mul continuous_const

theorem segment_flux (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) (s t : ℝ) :
    flux (Q + s • T) (t • T) (t • η) ξ =
      ∫ y in s..s + t, directionalVolume Q T η ξ y := by
  rw [flux_angle_smul,← localized_flux,radial_integral]
  have he (x : ℝ) : Q + s • T + x • t • T = Q + (s + t * x) • T := by
    rw [smul_smul,mul_comm x,add_smul,add_assoc]
  simp_rw [he]
  simpa only [smul_eq_mul,mul_zero,mul_one,add_zero,directionalVolume] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (directionalVolume Q T η ξ) t s

theorem segment_split (Q T : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) (m b : ℝ) :
    flux (Q - m • T) (b • T) (b • η) ξ =
      flux Q ((b - m) • T) ((b - m) • η) ξ - flux Q ((-m) • T) ((-m) • η) ξ := by
  have hf (v : ℝ) : flux Q (v • T) (v • η) ξ =
      ∫ y in (0 : ℝ)..v, directionalVolume Q T η ξ y := by
    simpa only [zero_smul,add_zero,zero_add] using segment_flux Q T η ξ 0 v
  rw [sub_eq_add_neg,← neg_smul,segment_flux,hf,hf,neg_add_eq_sub]
  have hc := direction_continuous Q T η ξ
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
