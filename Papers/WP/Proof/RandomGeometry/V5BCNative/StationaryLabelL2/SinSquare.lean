import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelL2.LogSquare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Squared log-sine is truly integrable at both angular endpoints. This is
proved by the elementary sine chord bound and the actual square-log
primitive, then reflection about pi/2; no moment assumption is used. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.StationaryLabelL2

lemma log_sin_square_bound (x : ℝ) (hx : 0<x) (hxπ : x≤Real.pi/2) :
    (Real.log (Real.sin x))^2≤2*(Real.log x)^2+2*(Real.log (2/Real.pi))^2 := by
  have hc : (0 : ℝ)<2/Real.pi := div_pos (by norm_num) Real.pi_pos
  have hs : 0<Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hh := Real.log_le_log (mul_pos hc hx) (Real.mul_le_sin hx.le hxπ)
  rw [Real.log_mul hc.ne' hx.ne'] at hh
  have hneg : Real.log (Real.sin x)≤0 := Real.log_nonpos hs.le (Real.sin_le_one x)
  have hu : -Real.log (Real.sin x)≤|Real.log x|+|Real.log (2/Real.pi)| := by
    linarith [neg_le_abs (Real.log x),neg_le_abs (Real.log (2/Real.pi))]
  have hsq := mul_self_le_mul_self (by linarith : 0≤-Real.log (Real.sin x)) hu
  nlinarith [sq_abs (Real.log x),sq_abs (Real.log (2/Real.pi)),
    sq_nonneg (|Real.log x|-|Real.log (2/Real.pi)|)]

lemma log_sin_square_half_integrable :
    IntervalIntegrable (fun x : ℝ => (Real.log (Real.sin x))^2) volume 0 (Real.pi/2) := by
  have hhalf : (0 : ℝ)≤Real.pi/2 := by positivity
  have hb : IntervalIntegrable (fun x : ℝ => 2*(Real.log x)^2+2*(Real.log (2/Real.pi))^2)
      volume 0 (Real.pi/2) :=
    ((log_square_intervalIntegrable _ hhalf).const_mul 2).add intervalIntegrable_const
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hhalf).mp hb
  refine hi.mono' ((Real.measurable_log.comp Real.continuous_sin.measurable).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact log_sin_square_bound x hx.1 hx.2

/-- Actual endpoint moment check needed for the original label L2 proof. -/
theorem log_sin_square_intervalIntegrable :
    IntervalIntegrable (fun x : ℝ => (Real.log (Real.sin x))^2) volume 0 Real.pi := by
  have hl := log_sin_square_half_integrable
  have hr := hl.comp_sub_left Real.pi
  simp only [sub_zero,show Real.pi-Real.pi/2=Real.pi/2 by ring,Real.sin_pi_sub] at hr
  exact hl.trans hr.symm

end WP.V5.Brownian.BC.StationaryLabelL2
