import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTranslate

/-! Reflection cancels the logarithm in the finite part of every odd moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def main (n : ℕ) (a : ℝ) := a ^ (n+2) / (2 * ((n : ℝ)+1) * (n+2))

theorem finite (n : ℕ) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, (a-t) ^ n * (t/2)) = main n a := by
  let f := fun t : ℝ => a/2 * t^n - 1/2 * t^(n+1)
  have he : (fun t : ℝ => (a-t) ^ n * (t/2)) = fun t => f (a-t) := by
    funext t
    unfold f
    rw [pow_succ]
    ring
  rw [he,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  have hu : Continuous (fun t : ℝ => a/2 * t^n) := by fun_prop
  have hv : Continuous (fun t : ℝ => 1/2 * t^(n+1)) := by fun_prop
  unfold f main
  rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem reflection {n : ℕ} (hn : Odd n) (a : ℝ) :
    (∫ t in -a..0, shift n a t) - (∫ t in -(-a)..0, shift n (-a) t) = main n a := by
  have hp : (∫ t in -a..0, shift n a t) = ∫ t in (0 : ℝ)..a, shift n a (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hi : IntervalIntegrable (fun t : ℝ => shift n a (-t)) volume 0 a :=
    ((shift_cont n a).comp continuous_neg).intervalIntegrable _ _
  rw [hp, neg_neg, intervalIntegral.integral_symm 0 a, sub_neg_eq_add,
    ← intervalIntegral.integral_add hi ((shift_cont n (-a)).intervalIntegrable _ _),
    ← finite n a]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [shift,fourMarkedGapLogarithm_reflection]
  rw [show t + -a = -(a-t) by ring,hn.neg_pow,show -t + a = a-t by ring]
  ring

def oddPart (n : ℕ) (a : ℝ) := main n a + tail n a - tail n (-a)

theorem odd_part {n : ℕ} (hn : Odd n) (a : ℝ) :
    moment n a - moment n (-a) = oddPart n a := by
  rw [split n a,split n (-a),oddPart]
  linarith [reflection hn a]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
