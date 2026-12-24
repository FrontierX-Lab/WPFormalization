import Papers.WP.Proof.AlgebraicGeometry.ActualCrossingTangentialDerivative

/-! A smooth cutoff height on the positive half-line with two levels of logarithmic growth. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing

open Filter Metric
open scoped _root_.Topology ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slow (t : ℝ) := Real.log (1 + Real.log t ^ 2)

theorem slow_smooth {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ slow t := by
  exact (contDiffAt_const.add ((contDiffAt_id.log ht.ne').pow 2)).log
    (show (1 : ℝ) + Real.log t ^ 2 ≠ 0 by positivity)

theorem slow_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt slow (2 * Real.log t / (1 + Real.log t ^ 2) / t) t := by
  have h := (((Real.hasDerivAt_log ht.ne').pow 2).const_add 1).log
    (show (1 : ℝ) + Real.log t ^ 2 ≠ 0 by positivity)
  convert h using 1
  · rfl
  norm_num [Pi.pow_apply]
  ring

theorem slow_bound {t : ℝ} (ht : 0 < t) :
    ‖deriv slow t‖ * t * (1 + |Real.log t|) ≤ 4 := by
  rw [(slow_deriv ht).deriv,Real.norm_eq_abs,abs_div,abs_div,abs_mul,abs_of_pos ht,
    abs_of_pos (show 0 < (1:ℝ) + Real.log t ^ 2 by positivity),
    abs_of_pos (show (0:ℝ) < 2 by norm_num),div_mul_cancel₀ _ ht.ne',div_mul_eq_mul_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_abs (Real.log t),sq_nonneg (|Real.log t| - 1)]

theorem slow_large (a : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → a ≤ slow t := by
  refine ⟨Real.exp (-(1 + Real.exp a)),Real.exp_pos _,fun t ht h => ?_⟩
  have h' := (Real.log_lt_iff_lt_exp ht).mpr h
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  have hh := Real.exp_pos a
  nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + Real.exp a)
    (show 1 + Real.exp a ≤ -Real.log t by linarith) 2]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Crossing
