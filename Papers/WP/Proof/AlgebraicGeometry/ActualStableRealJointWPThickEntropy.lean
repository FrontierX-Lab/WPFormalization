import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickMajorant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickKernel

/-! Integrable upper bound for entropy on a punctured logarithmic cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Real Filter MeasureTheory Set Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder


def cost (B K : ℝ) := K + (B + 3) * (4 * exp B * K + 32)

theorem cost_nonneg {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ cost B K := by
  unfold cost
  positivity

theorem short_range {B K h d r L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hh : -B ≤ h) (hr : 0 ≤ r)
    (hK : exp h * L ≤ K * d) (hf : 0 < r → L ≤ 8 / r ^ 2 * d) :
    (1 + r) ^ 2 * L ≤ (4 * exp B * K + 32) * d := by
  have hk : 0 ≤ K * d := (mul_nonneg (exp_pos _).le hL).trans hK
  rcases le_total r 1 with h₁|h₁
  · have hc : L ≤ exp B * (K * d) := by
      calc
        _ = exp B * (exp (-B) * L) := by
          rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) hL).trans hK) (exp_pos _).le
    have h₂ : (1 + r) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₂ hL]
  have hp : 0 < r := by linarith
  have hc := hf hp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hc
  have h₂ : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₂ hL,mul_nonneg (exp_pos B).le hk]

theorem entropy_bound {B K h r L : ℝ} {z : ℂ} {d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hL : 0 ≤ L) (hh : -B ≤ h) (hr : 0 ≤ r)
    (hK : exp h * L ≤ K * (d / Complex.normSq z))
    (hf : 0 < r → L ≤ 8 / r ^ 2 * (d / Complex.normSq z)) :
    |h| * L ≤ cost B K * d * ((1 + r) ^ (-(3 / 2) : ℝ) / ‖z‖ ^ 2) := by
  have he := short_range (div_nonneg hd (Complex.normSq_nonneg z)) hL hh hr hK hf
  have ht : 1 ≤ 1 + r := le_add_of_nonneg_right hr
  have hh' := exponential_majorant hB hh ht
  have ht' : 0 < 1 + r := by linarith
  have hm : |h| * L * (1 + r) ^ (3 / 2 : ℝ) ≤ cost B K * (d / Complex.normSq z) := by
    unfold cost
    nlinarith [mul_le_mul_of_nonneg_right hh' hL, mul_le_mul_of_nonneg_left he
      (show 0 ≤ B + 3 by linarith)]
  rw [rpow_neg ht'.le]
  refine ((le_div_iff₀ (rpow_pos_of_pos ht' (3 / 2 : ℝ))).mpr hm).trans_eq ?_
  rw [Complex.normSq_eq_norm_sq]
  simp only [div_eq_mul_inv]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder
