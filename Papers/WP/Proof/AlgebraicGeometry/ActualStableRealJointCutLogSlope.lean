import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogScale

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



theorem log_step {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (Real.log t - Real.log s) * s ≤ t - s := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
  rw [Real.log_div ht.ne' hs.ne'] at h
  have he := mul_le_mul_of_nonneg_right h hs.le
  rwa [sub_mul (t / s) 1,div_mul_cancel₀ _ hs.ne',one_mul] at he

theorem step_upper (n : ℕ) :
    step n * (1 + Real.log ((n : ℝ) + 4)) * ((n : ℝ) + 4) ≤ 1 := by
  let u := (n : ℝ) + 4
  let v := ((n + 1 : ℕ) : ℝ) + 4
  have hu : 1 ≤ u := by unfold u; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv : v = u + 1 := by unfold u v; push_cast; ring
  have h := log_step (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hu))
    (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (show 1 ≤ v by linarith)))
  rw [add_sub_add_left_eq_sub] at h
  have he := log_step (by linarith : 0 < u) (by linarith : 0 < v)
  refine (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ u)).trans (he.trans ?_)
  linarith

theorem step_scaled {n : ℕ} {r : ℝ} (h : radius n / 4 ≤ r) (hr : r ≤ 1) :
    step n * ((1 - Real.log r) * (1 + Real.log (1 - Real.log r))) ≤ 1 := by
  have hp : 0 < r := lt_of_lt_of_le (div_pos (radius_pos n) (by norm_num)) h
  have hd : 1 ≤ 1 - Real.log r := by linarith [Real.log_nonpos hp.le hr]
  have hb : 1 - Real.log r ≤ (n : ℝ) + 4 := by
    have hl := Real.log_le_log (div_pos (radius_pos n) (by norm_num)) h
    rw [radius,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hn := step_positive n
  have hl := Real.log_nonneg hd
  rw [mul_comm (1 - Real.log r),← mul_assoc]
  refine le_trans ?_ (step_upper n)
  have hd' : 0 < 1 - Real.log r := by linarith
  have ht := Real.log_nonneg (hd.trans hb)
  gcongr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
