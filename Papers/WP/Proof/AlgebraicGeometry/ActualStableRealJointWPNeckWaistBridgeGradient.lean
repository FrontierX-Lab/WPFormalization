import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentBridge

/-! Isolate the derivative of a scalar cutoff in the bridge endpoint. -/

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



theorem reverse_flux (Q A : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    flux (Q + A) (-A) η ξ = flux Q A η ξ := by
  have h := segment_flux Q A η ξ 1 (-1)
  have k := segment_flux Q A η ξ 0 1
  rw [flux_angle_smul] at h
  simp only [one_smul, neg_smul, neg_one_mul, add_neg_cancel] at h
  simp only [zero_smul, add_zero, one_smul, zero_add] at k
  rw [intervalIntegral.integral_symm, ← k] at h
  exact neg_injective h

theorem bridge_gradient (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ η : E →L[ℝ] ℝ) (v u : ℝ) :
    let A := realModelOneWedge η β + B
    bridge Q T A θ (u • β) ζ ξ v =
      flux (Q + A) (v • T - A) (v • θ) ξ -
        u * flux (Q + B) (turnBend T θ ζ v - B) β ξ := by
  intro A
  have hh (C D : Alt d 2) : flux (Q + C) (D - C) β ξ = flux (Q + D) (C - D) β ξ := by
    rw [← reverse_flux, show Q + C + (D - C) = Q + D by abel, neg_sub]
  have hb : flux (Q + A) (turnBend T θ ζ v - A) β ξ =
      flux (Q + B) (turnBend T θ ζ v - B) β ξ := by
    rw [hh, hh B]
    unfold A
    rw [add_sub_assoc, along_angle]
  rw [bridge, flux_sub, hb, flux_angle_smul, turnBend, add_sub_assoc, along_angle,
    flux_angle_smul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
