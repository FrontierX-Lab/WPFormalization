import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularSelf

/-! Localize a single curvature factor in a mixed volume by finite interpolation. -/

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



theorem flux_angle_smul (Q A : Alt d 2) (η : Alt d 1) (ζ : E →L[ℝ] ℝ) (r : ℝ) :
    flux Q A (r • η) ζ = r * flux Q A η ζ := by
  have hz := flux_sub Q A η η ζ 1
  rw [one_smul,sub_self,one_mul,sub_self] at hz
  have h := flux_sub Q A (r • η) η ζ r
  rw [sub_self,hz] at h
  exact sub_eq_zero.mp h.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
