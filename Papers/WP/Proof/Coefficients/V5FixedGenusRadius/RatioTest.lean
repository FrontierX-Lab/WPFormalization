import Papers.WP.Proof.Coefficients.V5FixedGenusRadius.Identification
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.MarkedRadius
open Set Filter WP.V5.Stage1.FixedGenusMarked
open scoped Topology

/-- Ordinary sequence algebra used ONLY as a helper: a nonzero power-law
coefficient tail at radius R gives the actual successive coefficient ratio.
The final geometric theorem obtains this tail internally from old ManZ. -/
theorem coefficient_ratio_of_power_tail (a : ℕ → ℝ) (R β C : ℝ)
    (hR : 0 < R) (hC : 0 < C)
    (ht : Tendsto (fun j : ℕ => a j*R^j/Real.rpow ((j : ℝ)+1) β) atTop (𝓝 C)) :
    Tendsto (fun j => a (j+1)/a j) atTop (𝓝 (1/R)) := by
  have hquot := (ht.comp (tendsto_add_atTop_nat 1)).div ht hC.ne'
  rw [div_self hC.ne'] at hquot
  have hpoly := shifted_power_ratio_tendsto 1 β
  have hlimit := (hquot.mul hpoly).div_const R
  simp only [one_mul] at hlimit
  apply hlimit.congr'
  filter_upwards [ht.eventually_const_lt hC] with j hj
  have hbase : 0 < (j : ℝ)+1 := by positivity
  have hnext : 0 < (j : ℝ)+1+1 := by positivity
  have ha : a j ≠ 0 := by
    intro he
    simp only [he,zero_mul,zero_div,lt_self_iff_false] at hj
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_add,Nat.cast_one,Real.rpow_eq_pow]
  rw [Real.div_rpow hnext.le hbase.le,pow_succ]
  field_simp [hR.ne',ha,(Real.rpow_pos_of_pos hbase β).ne',
    (Real.rpow_pos_of_pos hnext β).ne']

theorem nonsummable_beyond_of_power_tail (a : ℕ → ℝ) (R β C : ℝ)
    (hR : 0 < R) (hC : 0 < C)
    (ht : Tendsto (fun j : ℕ => a j*R^j/Real.rpow ((j : ℝ)+1) β) atTop (𝓝 C))
    (x : ℝ) (hx : R<x) : ¬Summable (fun j => a j*x^j) := by
  have hcoef := coefficient_ratio_of_power_tail a R β C hR hC ht
  have hratio := hcoef.mul_const x
  have hlimit : 1 < (1/R)*x := by
    have he := (one_lt_div hR).mpr hx
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using he
  apply not_summable_of_ratio_test_tendsto_gt_one hlimit
  apply hratio.congr'
  have hpos : ∀ᶠ j in atTop, 0 < a j := by
    filter_upwards [ht.eventually_const_lt hC] with j hj
    have hp : 0 < Real.rpow ((j : ℝ)+1) β := Real.rpow_pos_of_pos (by positivity) _
    have hm := (div_pos_iff_of_pos_right hp).mp hj
    exact (mul_pos_iff_of_pos_right (pow_pos hR j)).mp hm
  have hpos1 := (tendsto_add_atTop_nat 1).eventually hpos
  filter_upwards [hpos,hpos1] with j hj hj1
  have hxp : 0 < x := hR.trans hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (mul_pos hj1 (pow_pos hxp _)),
    abs_of_pos (mul_pos hj (pow_pos hxp _)),pow_succ]
  field_simp [hj.ne',hxp.ne']

end WP.V5.Stage1.MarkedRadius
