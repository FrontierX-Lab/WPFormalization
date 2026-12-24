import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Saddle

/-! The exponential tilt keeps the residual planar saddle inside the
critical disk and preserves a fixed fraction of its deficit. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointPlanar
open Set WP.Analysis

theorem tilted_deficit_lower (x v : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hv : v ∈ Icc (0 : ℝ) ((1 - x / xCritical) / 2)) :
    (1 - x / xCritical) / 2 ≤ 1 - (x * Real.exp v) / xCritical := by
  have hxc := xCritical_pos_parameter
  have hquot : 0 ≤ x / xCritical := div_nonneg hx.1.le hxc.le
  have hv1 : v < 1 := by linarith [hv.2]
  have hexp := Real.exp_bound_div_one_sub_of_interval hv.1 hv1
  have hmul := mul_le_mul_of_nonneg_left hexp hquot
  have htilt : (x * Real.exp v) / xCritical ≤ (x / xCritical) / (1 - v) := by
    convert hmul using 1 <;> ring
  have hp : 0 < 1 - v := by linarith
  have hb : (x / xCritical) / (1 - v) ≤ 1 - (1 - x / xCritical) / 2 := by
    apply (div_le_iff₀ hp).mpr
    have hn : 0 ≤ ((1 - x / xCritical) / 2) * v := by
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr ((div_lt_one hxc).mpr hx.2).le)
        (by norm_num)) hv.1
    nlinarith only [hv.2, hn]
  linarith only [htilt.trans hb]

end WP.V5.EndpointPlanar
