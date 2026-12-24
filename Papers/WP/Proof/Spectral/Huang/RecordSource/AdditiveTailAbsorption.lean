import Papers.WP.Proof.Spectral.CriticalDeepAbsorption
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral
open Real

/-- Uniform absorption of the raw carrier and separating logarithmic costs by
Huang's full binomial lower bound. A larger absolute coefficient permits an
elementary square-root estimate for the logarithm throughout the range. -/
theorem criticalDeepExponent_le_additive (g s t : ℝ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hg : 16777216 * s * (s + t ^ 2) ≤ g) :
    criticalDeepExponent g s t ≤ g * log (64 * s) / (128 * s) := by
  let v := g / s
  let L := log (64 * s)
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hv0 : 0 < v := div_pos hg0 hs0
  have hvg : v * s = g := div_mul_cancel₀ _ hs0.ne'
  have hv : 16777216 * (s + t ^ 2) ≤ v := by
    apply (le_div_iff₀ hs0).2
    convert hg using 1 <;> ring
  have hL : 1 ≤ L := by
    have h64 : log (64 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have hEq : log (64 : ℝ) = 6 * log 2 := by
      rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, log_pow]
      norm_num
    rw [hEq] at h64
    linarith [Real.log_two_gt_d9]
  have hlog_s : log s ≤ L := Real.log_le_log hs0 (by linarith)
  have hlog_four : log (4 : ℝ) ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hsum : t ≤ s + t ^ 2 := by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht)]
  have htL : t * L ≤ (s + t ^ 2) * L := mul_le_mul_of_nonneg_right hsum (by linarith)
  have hlab : s * log (2 * t) ≤ 2 * ((s + t ^ 2) * L) := by
    rcases le_or_gt t s with hts | hts
    · have hlog : log (2 * t) ≤ L := Real.log_le_log (by positivity) (by linarith)
      calc
        _ ≤ s * L := mul_le_mul_of_nonneg_left hlog hs0.le
        _ ≤ 2 * ((s + t ^ 2) * L) := by
          nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ L by linarith), mul_nonneg hs0.le (show 0 ≤ L by linarith)]
    · have hlog : log (2 * t) ≤ 2 * t := log_le_self (by positivity)
      calc
        _ ≤ s * (2 * t) := mul_le_mul_of_nonneg_left hlog hs0.le
        _ ≤ 2 * t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hts.le ht0.le]
        _ ≤ 2 * ((s + t ^ 2) * L) := by
          have hh := le_mul_of_one_le_right (show 0 ≤ s + t ^ 2 by positivity) hL
          nlinarith
  have hv_sqrt : (sqrt v) ^ 2 = v := sq_sqrt hv0.le
  have hthreshold : (4096 * t) ^ 2 ≤ (sqrt v) ^ 2 := by
    rw [hv_sqrt]
    nlinarith
  have hroot : 4096 * t ≤ sqrt v := by
    exact (sq_le_sq₀ (by positivity : 0 ≤ 4096 * t) (sqrt_nonneg v)).mp hthreshold
  have hroot_absorb : 8 * t * sqrt v ≤ v * L / 512 := by
    have hh := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg v)
    have hh' := le_mul_of_one_le_right hv0.le hL
    nlinarith
  have hlog_v : log v ≤ 2 * sqrt v := by
    have hEq : log v = (2 : ℝ) * log (sqrt v) := by
      rw [← hv_sqrt, log_pow]
      norm_num
    rw [hEq]
    linarith [log_le_self (sqrt_nonneg v)]
  have hlog_g : log g ≤ L + 2 * sqrt v := by
    rw [← hvg, log_mul hv0.ne' hs0.ne']
    linarith
  have hfirst : 4 * t * log g ≤ 4 * t * L + 8 * t * sqrt v := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_g (show 0 ≤ 4 * t by positivity)]
  have hlast : 3 * t * log 4 ≤ 3 * t * L := by
    exact mul_le_mul_of_nonneg_left hlog_four (by positivity)
  have hvL : (s + t ^ 2) * L ≤ v * L / 16777216 := by
    have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ L by linarith)
    nlinarith
  unfold criticalDeepExponent
  calc
    _ ≤ 9 * ((s + t ^ 2) * L) + v * L / 512 := by linarith
    _ ≤ v * L / 128 := by
      nlinarith [mul_nonneg hv0.le (show 0 ≤ L by linarith)]
    _ = _ := by
      unfold v L
      ring

end WP.V5.Spectral
