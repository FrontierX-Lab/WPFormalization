import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngularPolynomial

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


theorem radial_derivative (Q A T : Alt d 2) (x : ℝ) :
    deriv (fun y : ℝ => liouville (Q + x • A + y • T)) 0 =
      ∑ i : Fin (d + 1), slot i x * ∑ j : Fin (d + 1),
        deriv (slot j) 0 * liouville (Q + node i • A + node j • T) := by
  rw [interpolate_deriv (volume_polynomial_line _ _)]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (t : ℝ) : Q + t • A + node j • T = Q + node j • T + t • A := by abel
  rw [h,interpolate (volume_polynomial_line (Q + node j • T) A) x,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,mul_left_comm]

theorem radial_integral (Q A T : Alt d 2) :
    localizedMass Q A T = ∫ x in (0 : ℝ)..1,
      deriv (fun y : ℝ => liouville (Q + x • A + y • T)) 0 := by
  simp_rw [radial_derivative]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_mul_const,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [radialWeight,mul_assoc]
  intro i _
  exact ((slot_smooth i).continuous.mul continuous_const).intervalIntegrable _ _

theorem radial_zero (Q A : Alt d 2) : localizedMass Q A 0 = 0 := by
  rw [radial_integral]
  simp

theorem radial_endpoint (Q A : Alt d 2) :
    localizedMass Q A A = liouville (Q + A) - liouville Q := by
  obtain ⟨p,_,hp⟩ := volume_polynomial_line Q A
  have h (x : ℝ) : deriv (fun y : ℝ => liouville (Q + x • A + y • A)) 0 =
      p.derivative.eval x := by
    have he : (fun y : ℝ => liouville (Q + x • A + y • A)) = fun y => p.eval (x + y) := by
      funext y
      rw [← hp, add_smul,add_assoc]
    rw [he]
    simpa [Function.comp_def] using
      ((p.hasDerivAt (x + 0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add x)).deriv
  rw [radial_integral]
  simp_rw [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable _ _), ← hp, ← hp, one_smul,zero_smul,add_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
