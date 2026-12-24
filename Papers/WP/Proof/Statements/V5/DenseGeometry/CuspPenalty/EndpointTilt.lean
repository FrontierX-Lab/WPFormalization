import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.EndpointAux
open Set

/-- Positive tilts of size at most half the ACTUAL endpoint deficit stay
inside the same open physical interval. The zero tilt is included. -/
theorem tilt_mem (x₀ x v : ℝ) (hx₀ : 0 < x₀)
    (hx : x ∈ Ioo x₀ xCritical)
    (hv : v ∈ Icc (0 : ℝ) ((1/2 : ℝ)*(1-x/xCritical))) :
    x * Real.exp v ∈ Ioo x₀ xCritical := by
  have hxp : 0 < x := hx₀.trans hx.1
  have hε : 0 < 1-x/xCritical :=
    sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hx.2)
  have hε1 : 1-x/xCritical < 1 := by
    have h := div_pos hxp Analysis.xCritical_pos_parameter
    linarith
  have hv1 : v < 1 := by linarith [hv.2]
  have hvε : v < 1-x/xCritical := by linarith [hv.2]
  have he := Real.exp_bound_div_one_sub_of_interval hv.1 hv1
  constructor
  · exact hx.1.trans_le (le_mul_of_one_le_right hxp.le (Real.one_le_exp_iff.mpr hv.1))
  · calc
      _ ≤ x * (1/(1-v)) := mul_le_mul_of_nonneg_left he hxp.le
      _ = x/(1-v) := by ring
      _ < xCritical := by
        apply (div_lt_iff₀ (sub_pos.mpr hv1)).mpr
        have h := (div_lt_iff₀ Analysis.xCritical_pos_parameter).mp
          (show x/xCritical < 1-v by linarith)
        nlinarith

end WP.V5.DenseGeometry.EndpointAux
