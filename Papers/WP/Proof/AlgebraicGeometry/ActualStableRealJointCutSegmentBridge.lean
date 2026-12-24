import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegmentAlong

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



def turnBend (T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (v : ℝ) :=
  realModelOneWedge (-ζ) θ + v • T

def bridge (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (v : ℝ) :=
  flux (Q + B) (turnBend T θ ζ v - B) (v • θ - β) ξ

def cornerError (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (v : ℝ) :=
  triangle Q β B (v • θ - β) (turnBend T θ ζ v - B) ξ

theorem endpoint_flux (Q T : Alt d 2) (θ : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (v : ℝ) :
    flux Q (turnBend T θ ζ v) (v • θ) ξ = flux Q (v • T) (v • θ) ξ := by
  rw [turnBend,flux_angle_smul,along_angle,flux_angle_smul]

theorem bridge_corner (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (v : ℝ) :
    cornerError Q T B θ β ζ ξ v =
      flux Q (v • T) (v • θ) ξ - flux Q B β ξ - bridge Q T B θ β ζ ξ v := by
  rw [cornerError,triangle,add_sub_cancel,add_sub_cancel,endpoint_flux]
  rfl

theorem oriented_error (Q T B : Alt d 2) (θ β : Alt d 1) (ζ ξ : E →L[ℝ] ℝ) (m a : ℝ) :
    flux (Q - m • T) (a • T) (a • θ) ξ - flux Q B β ξ =
      bridge Q T B θ β ζ ξ (a - m) - flux Q ((-m) • T) ((-m) • θ) ξ +
        cornerError Q T B θ β ζ ξ (a - m) := by
  rw [segment_split,bridge_corner]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
