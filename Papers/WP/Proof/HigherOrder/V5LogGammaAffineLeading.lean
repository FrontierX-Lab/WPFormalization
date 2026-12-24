import Papers.WP.Proof.Analysis.GammaShift
import Mathlib

/-! Explicit O(1/x) affine-Gamma logarithmic main terms from the existing
proved Stirling bound, and the elementary small logarithm bound. -/
set_option autoImplicit false
noncomputable section
namespace WP.Analysis.V5
open Real

lemma logGamma_affine_leading_error (x a : ℝ) (ha : 2*|a|+4 ≤ x) :
    |Real.log (Real.Gamma (x+a))-logGammaMain x-a*Real.log x| ≤
      (16+2*(|a|+1)^2)/x := by
  have hx : 2 ≤ x := by linarith [abs_nonneg a]
  have hxpos : 0 < x := by linarith
  have hxa : 2 ≤ x+a := by linarith [neg_abs_le a]
  have hxapos : 0 < x+a := by linarith
  have h1 := logGamma_stirling_error (x+a) hxa
  have h2 := logGammaMain_shift_error x a hx (by linarith)
  have hden : 8/(x+a) ≤ 16/x := by
    apply (div_le_div_iff₀ hxapos hxpos).mpr
    linarith [neg_abs_le a]
  calc
    _ ≤ |Real.log (Real.Gamma (x+a))-logGammaMain (x+a)|+
        |logGammaMain (x+a)-logGammaMain x-a*Real.log x| := by
      convert abs_add_le (Real.log (Real.Gamma (x+a))-logGammaMain (x+a))
        (logGammaMain (x+a)-logGammaMain x-a*Real.log x) using 1
      ring
    _ ≤ 8/(x+a)+(2*(|a|+1)^2)/x := add_le_add h1 h2
    _ ≤ 16/x+(2*(|a|+1)^2)/x := add_le_add hden le_rfl
    _ = _ := by ring

lemma abs_log_one_sub_le_twice (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    |Real.log (1-u)| ≤ 2*u := by
  have hsmall : |u| < 1 := by rw [abs_of_nonneg hu]; linarith
  have he : |Real.log (1-u)| ≤ u/(1-u) := by
    simpa [abs_of_nonneg hu] using Real.abs_log_sub_add_sum_range_le hsmall 0
  apply he.trans
  apply (div_le_iff₀ (by linarith : 0 < 1-u)).mpr
  nlinarith [mul_nonneg hu (show 0 ≤ 1-2*u by linarith)]

end WP.Analysis.V5
