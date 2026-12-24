import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact logarithmic algebra on the positive part of the original normalization. -/
noncomputable section
namespace WP.Probability.LogScaleTransfer

/-- The quartic exponent and the original positive normalizing constant are retained. -/
theorem quartic_log_normalization (x v s : ℝ) (hx : 0 < x) (hv : 0 < v)
    (hs : 1 < s) :
    Real.log x / Real.log s - 4 =
      (Real.log (x / (v * s ^ 4)) + Real.log v) * (Real.log s)⁻¹ := by
  have hspos : 0 < s := lt_trans zero_lt_one hs
  have hlog : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  rw [Real.log_div hx.ne' (mul_ne_zero hv.ne' (pow_ne_zero _ hspos.ne')),
    Real.log_mul hv.ne' (pow_ne_zero _ hspos.ne'), Real.log_pow]
  field_simp [hlog]
  ring

end WP.Probability.LogScaleTransfer
