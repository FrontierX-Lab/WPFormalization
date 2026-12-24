import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourSmallAngleLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The original one-quarter label scale carries both the clock/splice
error and the change to the retained child's true own size. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.V5.Brownian.BC

private theorem finite_signed_normalization_diff_mul (n m K : ℝ)
    (hm : 0 < m) (hnm : m ≤ n) (hK : 0 ≤ K) :
    (m^(-(1/4 : ℝ)) - n^(-(1/4 : ℝ))) * (8 * m * K) ≤
      n^(-(1/4 : ℝ)) * (8 * (n - m) * K) := by
  have hn : 0 < n := hm.trans_le hnm
  let a := n^(1/4 : ℝ)
  let b := m^(1/4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have hb : 0 < b := Real.rpow_pos_of_pos hm _
  have hab : b ≤ a := Real.rpow_le_rpow hm.le hnm (by norm_num)
  have ha4 : a^4 = n := by
    dsimp only [a]
    rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
    norm_num
  have hb4 : b^4 = m := by
    dsimp only [b]
    rw [← Real.rpow_natCast,← Real.rpow_mul hm.le]
    norm_num
  rw [Real.rpow_neg hm.le,Real.rpow_neg hn.le]
  change (b⁻¹ - a⁻¹)*(8 * m * K) ≤ a⁻¹*(8*(n - m)*K)
  have hPow : (a - b)*b^3 ≤ n - m := by
    rw [← ha4,← hb4,show a^4 - b^4 = (a - b)*(a^3 + a^2 * b + a * b^2 + b^3) by ring]
    have hA3 : 0 ≤ a^3 := pow_nonneg ha.le _
    have hAB : 0 ≤ a^2 * b := mul_nonneg (sq_nonneg _) hb.le
    have hBA : 0 ≤ a * b^2 := mul_nonneg ha.le (sq_nonneg _)
    have hExtra : b^3 ≤ a^3 + a^2 * b + a * b^2 + b^3 := by linarith
    exact mul_le_mul_of_nonneg_left hExtra (sub_nonneg.mpr hab)
  calc
    _ = a⁻¹ * (8 * K*((a - b)*b^3)) := by rw [← hb4]; field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 8 * K by positivity)
      have hv := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)
      simpa only [mul_right_comm (8 : ℝ) K (n - m)] using hv

/-- Apply the genuine one-quarter vertical normalization at two exact
sizes. The bound allows a raw path of size at most eight times its
length scale and true local increment bound. -/
theorem original_signed_label_splice_normalized_error (n m K M x y : ℝ)
    (hm : 0 < m) (hnm : m ≤ n) (hK : 0 ≤ K)
    (hDiff : |x - y| ≤ M * K) (hBound : |y| ≤ 8 * m * K) :
    |n^(-(1/4 : ℝ))*x - m^(-(1/4 : ℝ))*y| ≤
      n^(-(1/4 : ℝ)) * ((M + 8*(n - m))*K) := by
  have hn : 0 < n := hm.trans_le hnm
  let a := n^(-(1/4 : ℝ))
  let b := m^(-(1/4 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg hn.le _
  have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hm hnm (by norm_num)
  have hScale : (b - a)*(8 * m * K) ≤ a*(8*(n - m)*K) :=
    finite_signed_normalization_diff_mul n m K hm hnm hK
  have he : |a * x - b * y| ≤ |a*(x - y)| + |(b - a)*y| := by
    calc
      _ = |a*(x - y) + -((b - a)*y)| := congrArg abs (by ring)
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (a*(x - y)) (-((b - a)*y))
  calc
    _ ≤ a*|x - y| + (b - a)*|y| := by rwa [abs_mul,abs_mul,abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr hab)] at he
    _ ≤ a*(M * K) + (b - a)*(8 * m * K) := add_le_add
      (mul_le_mul_of_nonneg_left hDiff ha) (mul_le_mul_of_nonneg_left hBound (sub_nonneg.mpr hab))
    _ ≤ a*(M * K) + a*(8*(n - m)*K) := add_le_add (le_refl _) hScale
    _ = _ := by ring

/-- The actual polynomial small-angle cutoff gives a logarithmic maximum
jump that vanishes after the original one-quarter normalization. -/
theorem original_signed_label_cutoff_scale_vanishes :
    Tendsto (fun n : ℕ => (((n : ℝ)+1)^(-(1/4 : ℝ))) *
      (2*(2 * Real.log (Real.pi / (2 * originalContourAngleCutoff n))))) atTop (𝓝 0) := by
  have hSize : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun x : ℝ => Real.log x * x^(-(1/4 : ℝ))) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg hx,div_eq_mul_inv]
  have hPow := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)
  have hLimit : Tendsto (fun x : ℝ => 12*(Real.log x * x^(-(1/4 : ℝ))) -
      (4 * Real.log 2)*x^(-(1/4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using (hLog.const_mul 12).sub (hPow.const_mul (4 * Real.log 2))
  refine (hLimit.comp hSize).congr' (Eventually.of_forall fun n => ?_)
  let x := (n : ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hRatio : Real.pi / (2 * (Real.pi / x^3)) = x^3/2 := by field_simp
  change _ = x^(-(1/4 : ℝ)) * (2*(2 * Real.log (Real.pi / (2 * (Real.pi / x^3)))))
  rw [hRatio,Real.log_div (by positivity : x^3 ≠ 0) (by norm_num),Real.log_pow]
  norm_num
  ring

end WP.V5.Brownian.BC
