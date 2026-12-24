import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularDouble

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



theorem self_flux (Q T : Alt d 2) (η : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (m b : ℝ) :
    boundaryFlux (levelForm Q T η ζ m 0) (levelForm Q T η ζ m b) η ξ =
      flux (Q - m • T) (b • T) η ξ := by
  have hh : levelForm Q T η ζ m b - levelForm Q T η ζ m 0 = b • T := by
    unfold levelForm
    rw [zero_sub,neg_smul,sub_smul]
    abel
  have he : levelForm Q T η ζ m 0 = Q - m • T + realModelOneWedge (-ζ) η := by
    unfold levelForm
    rw [zero_sub,neg_smul]
    abel
  rw [boundaryFlux,hh,he]
  cases d with
  | zero => rfl
  | succ j =>
    rw [flux_succ,flux_succ,linear_crossed,linear_crossed,
      add_right_comm (Q - m • T) (realModelOneWedge (-ζ) η),angular_cross]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
