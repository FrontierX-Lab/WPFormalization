import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBridgeGradient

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



def gradientFlux (Q D A : Alt d 2) (θ β : Alt d 1) (ξ η : E →L[ℝ] ℝ) :=
  let B := realModelOneWedge η β + A
  flux (Q + B) (D - B) θ ξ - flux (Q + A) (D - A) θ ξ

theorem bridge_gradient_split (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ η : E →L[ℝ] ℝ) (v u : ℝ) :
    bridge Q T (realModelOneWedge η β + B) θ (u • β) ζ ξ v =
      bridge Q T B θ (u • β) ζ ξ v + gradientFlux Q (v • T) B (v • θ) β ξ η := by
  have h := bridge_gradient Q T B θ β ζ ξ 0 v u
  simp only [Surgery.one_zero, zero_add] at h
  rw [bridge_gradient, h]
  unfold gradientFlux
  dsimp only
  ring

theorem gradientFlux_zero (Q D A : Alt d 2) (θ β : Alt d 1) (ξ : E →L[ℝ] ℝ) :
    gradientFlux Q D A θ β ξ 0 = 0 := by
  simp only [gradientFlux, Surgery.one_zero, zero_add, sub_self]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
