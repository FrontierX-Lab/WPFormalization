import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentCorner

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



theorem flux_covector_add (Q A : Alt d 2) (η : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) :
    flux Q A η (ζ + ξ) = flux Q A η ζ + flux Q A η ξ := by
  cases d with
  | zero => simp [flux]
  | succ j =>
    have h : (ζ + ξ).smulRight (transgress Q A η j) =
        ζ.smulRight (transgress Q A η j) + ξ.smulRight (transgress Q A η j) := by
      ext v w
      simp [add_smul]
    simp only [flux_succ,realModelOneWedge,← alternatizeUncurryFinCLM_apply,h,_root_.map_add,
      ContinuousAlternatingMap.add_apply,add_div]

theorem corner_linear (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ z : E →L[ℝ] ℝ)
    (v t u : ℝ) :
    cornerError Q T B θ β ζ (t • ξ + u • z) v =
      t * cornerError Q T B θ β ζ ξ v + u * cornerError Q T B θ β ζ z v := by
  simp only [cornerError,triangle,flux_covector_add,flux_smul]
  ring

theorem corner_off (Q T : Alt d 2) (θ : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (v : ℝ) :
    cornerError Q T 0 θ 0 ζ ξ v = 0 := by
  have hz : flux Q 0 0 ξ = 0 := by simpa using flux_angle_smul Q 0 θ ξ 0
  simp only [cornerError,triangle,hz,zero_add,sub_zero,add_zero,sub_self]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
