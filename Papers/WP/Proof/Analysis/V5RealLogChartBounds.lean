import Papers.WP.Proof.Analysis.GaussianCharacteristicError
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Elementary real logarithm bounds and genuine Cauchy estimates for the
actual leading-model Gaussian chart. These lemmas assume only ordinary
analytic germs and their explicit bounded values, never a desired MGF error. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP WP.Analysis Set Complex

lemma abs_log_one_add_le_two (e : ℝ) (he : |e| ≤ 1/2) :
    |Real.log (1+e)| ≤ 2*|e| := by
  have hep : 0 < 1+e := by linarith [(abs_le.mp he).1]
  have hc := Complex.norm_log_one_add_half_le_self
    (show ‖(e:ℂ)‖ ≤ 1/2 by simpa only [Complex.norm_real,Real.norm_eq_abs] using he)
  rw [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_log hep.le,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at hc
  linarith [abs_nonneg e]

lemma log_difference_le_relative (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hrel : |a/b-1| ≤ 1/2) :
    |Real.log a-Real.log b| ≤ (2/b)*|a-b| := by
  rw [←Real.log_div ha.ne' hb.ne']
  have he := abs_log_one_add_le_two (a/b-1) hrel
  have h1 : 1+(a/b-1)=a/b := by ring
  rw [h1] at he
  have hab : a/b-1=(a-b)/b := by field_simp
  rw [hab,abs_div,abs_of_pos hb] at he
  exact he.trans_eq (by ring)

lemma abs_log_norm_le (z : ℂ) (hz : ‖z-1‖ ≤ 1/2) :
    |Real.log ‖z‖| ≤ 2*‖z-1‖ := by
  have hn : |‖z‖-1| ≤ ‖z-1‖ := by simpa only [norm_one] using abs_norm_sub_norm_le z 1
  have hl := abs_log_one_add_le_two (‖z‖-1) (hn.trans hz)
  rw [show 1+(‖z‖-1)=‖z‖ by ring] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left hn (by norm_num))

lemma model_chart_log_error (L A : ℂ → ℂ) (R C D u m : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hLa : AnalyticOnNhd ℂ L (Metric.ball 0 R))
    (hAa : AnalyticOnNhd ℂ A (Metric.ball 0 R))
    (hL0 : L 0=0) (hL1 : coeff L 1=0) (hL2 : coeff L 2=(1/2:ℂ)) (hA0 : A 0=1)
    (hbL : ∀ z : ℂ, ‖z‖ < R → ‖L z‖ ≤ C*‖z‖^2)
    (hbA : ∀ z : ℂ, ‖z‖ < R → ‖A z‖ ≤ D)
    (hu : |u| ≤ R/4) (hAsmall : (4*D/R)*|u| ≤ 1/2)
    (hm : 0 < m) (htrace : Complex.exp (L (u:ℂ))*A (u:ℂ)=(m:ℂ)) :
    |Real.log m-u^2/2| ≤ (4*C/R)*|u|^3+(8*D/R)*|u| := by
  let r : ℝ := R/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hLc : DifferentiableOn ℂ L (Metric.closedBall 0 r) := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hLa z (by simpa only [Metric.mem_ball,dist_zero_right] using hn.trans_lt hrR)).differentiableAt.differentiableWithinAt
  have hAc : DifferentiableOn ℂ A (Metric.closedBall 0 r) := by
    intro z hz
    have hn : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hAa z (by simpa only [Metric.mem_ball,dist_zero_right] using hn.trans_lt hrR)).differentiableAt.differentiableWithinAt
  have hLs : ∀ z ∈ Metric.sphere (0:ℂ) r, ‖L z‖ ≤ C*r^2 := by
    intro z hz
    have hn : ‖z‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    simpa only [hn] using hbL z (hn.trans_lt hrR)
  have hAs : ∀ z ∈ Metric.sphere (0:ℂ) r, ‖A z‖ ≤ D := by
    intro z hz
    have hn : ‖z‖=r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    exact hbA z (hn.trans_lt hrR)
  have hnu : ‖(u:ℂ)‖ ≤ r/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp only [r]
    linarith
  have hquad := complex_quadratic_remainder_bound L r (C*r^2) hr (by positivity) hLc hLs (u:ℂ) hnu
  have hc0 : coeff L 0=0 := by simpa only [WP.coeff,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one] using hL0
  have hp : (1/2:ℂ)*(u:ℂ)^2=((u^2/2:ℝ):ℂ) := by push_cast; ring
  rw [hc0,hL1,hL2,zero_mul,zero_add,zero_add,hp,Complex.norm_real,Real.norm_eq_abs] at hquad
  have hfactor : 2*(C*r^2)/r^3=4*C/R := by dsimp [r]; field_simp; ring
  rw [hfactor] at hquad
  have hlinear := analytic_value_sub_zero_norm_bound A r D hr hD hAc hAs (u:ℂ) hnu
  rw [hA0,Complex.norm_real,Real.norm_eq_abs] at hlinear
  have hfactorA : 2*D/r=4*D/R := by dsimp [r]; field_simp; ring
  rw [hfactorA] at hlinear
  have hAhalf : ‖A (u:ℂ)-1‖ ≤ 1/2 := hlinear.trans hAsmall
  have hAnorm : 0 < ‖A (u:ℂ)‖ := by
    have hn : |‖A (u:ℂ)‖-1| ≤ ‖A (u:ℂ)-1‖ := by simpa only [norm_one] using abs_norm_sub_norm_le (A (u:ℂ)) 1
    linarith [(abs_le.mp (hn.trans hAhalf)).1]
  have heq : m = Real.exp ((L (u:ℂ)).re)*‖A (u:ℂ)‖ := by
    have he := congrArg norm htrace
    rw [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at he
    exact he.symm
  have hl : |(L (u:ℂ)).re-u^2/2| ≤ (4*C/R)*|u|^3 := by
    have he := Complex.abs_re_le_norm (L (u:ℂ)-((u^2/2:ℝ):ℂ))
    simpa only [Complex.sub_re,Complex.ofReal_re] using he.trans hquad
  rw [heq,Real.log_mul (Real.exp_pos _).ne' hAnorm.ne',Real.log_exp]
  have hlog := (abs_log_norm_le (A (u:ℂ)) hAhalf).trans
    (mul_le_mul_of_nonneg_left hlinear (by norm_num : (0:ℝ) ≤ 2))
  calc
    _ = |((L (u:ℂ)).re-u^2/2)+Real.log ‖A (u:ℂ)‖| := by congr 1; ring
    _ ≤ |(L (u:ℂ)).re-u^2/2|+|Real.log ‖A (u:ℂ)‖| := abs_add_le _ _
    _ ≤ _ := by
      convert add_le_add hl hlog using 1
      ring

end WP.V5.Stage1.CoefficientCLT
