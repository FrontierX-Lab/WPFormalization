import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Explicit Abel integral for the time-one kernel on the hyperbolic plane. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

theorem profile_abel {r : ℝ} (hr : 0 ≤ r) :
    profile (Real.cosh r) =
      ∫ s in Ioi r, s * Real.exp (-s ^ 2 / 4) / Real.sqrt (Real.cosh s - Real.cosh r) := by
  let f := fun w : ℝ => Real.arcosh (Real.cosh r + w ^ 2)
  have hc := Real.one_le_cosh r
  have hp (w : ℝ) (hw : 0 < w) : 1 < Real.cosh r + w ^ 2 :=
    hc.trans_lt (lt_add_of_pos_right _ (sq_pos_of_pos hw))
  have hi : f '' Ioi 0 = Ioi r := by
    ext s
    constructor
    · rintro ⟨w,hw,rfl⟩
      change r < Real.arcosh (Real.cosh r + w ^ 2)
      nth_rw 1 [← Real.arcosh_cosh hr]
      exact (Real.arcosh_lt_arcosh (Real.cosh_pos _) (zero_lt_one.trans (hp w hw))).mpr
        (lt_add_of_pos_right _ (sq_pos_of_pos hw))
    · intro hs
      change r < s at hs
      have h : Real.cosh r < Real.cosh s := by
        rw [Real.cosh_lt_cosh,abs_of_nonneg hr,abs_of_nonneg (hr.trans hs.le)]
        exact hs
      refine ⟨Real.sqrt (Real.cosh s - Real.cosh r),Real.sqrt_pos.mpr (sub_pos.mpr h),?_⟩
      unfold f
      rw [Real.sq_sqrt (sub_nonneg.mpr h.le),add_sub_cancel,Real.arcosh_cosh (hr.trans hs.le)]
  have hm : MonotoneOn f (Ioi 0) := by
    intro w hw v hv h
    exact (Real.arcosh_le_arcosh (zero_lt_one.trans (hp w hw))
      (zero_lt_one.trans (hp v hv))).mpr
      (add_le_add le_rfl (pow_le_pow_left₀ (le_of_lt hw) h 2))
  have hd (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f ((Real.sinh (f w))⁻¹ * (2 * w)) (Ioi 0) w := by
    have hc' := Real.hasDerivAt_arcosh (x := Real.cosh r + w ^ 2) (hp w hw)
    rw [← Real.sinh_arcosh (hp w hw).le] at hc'
    have hq : HasDerivAt (fun v => Real.cosh r + v ^ 2) (2 * w) w := by
      simpa using (((hasDerivAt_id' w).pow 2).const_add (Real.cosh r))
    exact (hc'.comp w hq).hasDerivWithinAt
  rw [← hi,integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm,
    profile, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro w hw
  change 0 < w at hw
  have hs : 0 < Real.sinh (f w) := Real.sinh_pos_iff.mpr (Real.arcosh_pos (hp w hw))
  have h : Real.cosh (f w) = Real.cosh r + w ^ 2 := Real.cosh_arcosh (hp w hw).le
  dsimp only
  rw [h,add_sub_cancel_left,Real.sqrt_sq hw.le,smul_eq_mul]
  change 2 * (f w / Real.sinh (f w) * Real.exp (-(f w) ^ 2 / 4)) = _
  field_simp

end WP.V5.Spectral.PlanarCutoffs.TimeOne
