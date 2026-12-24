import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentOriented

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



theorem singleton_flux (Q : Alt d 2) (η : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    flux Q 0 η ξ = deriv (fun z : ℝ => liouville (Q + z • realModelOneWedge ξ η)) 0 := by
  rw [← localized_flux,radial_integral]
  simp

theorem along_angle (Q T : Alt d 2) (η : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) :
    flux Q (realModelOneWedge ζ η + T) η ξ = flux Q T η ξ := by
  have he (s : ℝ) : Q + s • (realModelOneWedge ζ η + T) =
      Q + s • T + realModelOneWedge (s • ζ) η := by
    have hw : realModelOneWedge (s • ζ) η = s • realModelOneWedge ζ η := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [realModelOneWedge_apply,_root_.smul_apply,smul_eq_mul,
        ContinuousAlternatingMap.smul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [smul_add,hw,add_comm (s • realModelOneWedge ζ η),add_assoc]
  rw [← localized_flux,← localized_flux,radial_integral,radial_integral]
  have hh (s : ℝ) :
      deriv (fun z : ℝ => liouville (Q + s • (realModelOneWedge ζ η + T) +
        z • realModelOneWedge ξ η)) 0 =
        deriv (fun z : ℝ => liouville (Q + s • T + z • realModelOneWedge ξ η)) 0 := by
    rw [← singleton_flux,← singleton_flux,he]
    simpa only [boundaryFlux,levelForm,sub_self,zero_smul,add_zero,sub_zero,neg_neg] using
      self_flux (Q + s • T) 0 η (-(s • ζ)) ξ 0 0
  simp_rw [hh]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
