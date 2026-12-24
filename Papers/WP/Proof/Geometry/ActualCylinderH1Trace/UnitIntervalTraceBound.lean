import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1Gluing

/-! The endpoint bound is OWN: it follows from the already proved exact
one-dimensional free-mode minimum. No trace inequality is admitted. -/

noncomputable section

open MeasureTheory Set

namespace WP.V5.Stage1.FermiCollar

theorem C1_unit_left_trace_bound (a : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    ‖u a‖ ^ 2 ≤ 2 * ∫ r in a..a + 1, ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2 := by
  let w : ℝ → ℂ := fun x => u (a + 1 - x)
  have hw : ContDiff ℝ 1 w := hu.comp (contDiff_const.sub contDiff_id)
  have hd (x : ℝ) : deriv w x = -(deriv u (a + 1 - x)) := by
    have h := (((hu.differentiable (by norm_num)) (a + 1 - x)).hasDerivAt).scomp x
      ((hasDerivAt_const x (a + 1)).sub (hasDerivAt_id x))
    simpa only [w, Function.comp_def, zero_sub, neg_one_smul] using h.deriv
  have he : complexModeEnergy 1 1 w =
      ∫ r in a..a + 1, ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2 := by
    unfold complexModeEnergy
    simp only [hd, norm_neg, one_pow, one_mul, w]
    rw [intervalIntegral.integral_comp_sub_left
      (fun r => ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2) (a + 1)]
    congr 1 <;> ring
  have hl := complexModeEnergy_lower_bound 1 1 (by norm_num) w hw
  have ht := half_le_tanh_of_one_le 1 (by norm_num)
  have hp := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u a‖)
  simp only [one_mul, w, add_sub_cancel_right, he] at hl
  linarith

theorem C1_unit_right_trace_bound (a : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) :
    ‖u (a + 1)‖ ^ 2 ≤ 2 * ∫ r in a..a + 1, ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2 := by
  let w : ℝ → ℂ := fun x => u (a + x)
  have hw : ContDiff ℝ 1 w := hu.comp (contDiff_const.add contDiff_id)
  have hd (x : ℝ) : deriv w x = deriv u (a + x) := by
    have h := (((hu.differentiable (by norm_num)) (a + x)).hasDerivAt).scomp x
      ((hasDerivAt_const x a).add (hasDerivAt_id x))
    simpa only [w, Function.comp_def, zero_add, one_smul] using h.deriv
  have he : complexModeEnergy 1 1 w =
      ∫ r in a..a + 1, ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2 := by
    unfold complexModeEnergy
    simp only [hd, one_pow, one_mul, w]
    rw [intervalIntegral.integral_comp_add_left
      (fun r => ‖deriv u r‖ ^ 2 + ‖u r‖ ^ 2) a]
    simp only [add_zero]
  have hl := complexModeEnergy_lower_bound 1 1 (by norm_num) w hw
  have ht := half_le_tanh_of_one_le 1 (by norm_num)
  have hp := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u (a + 1)‖)
  simp only [one_mul, w, he] at hl
  linarith

end WP.V5.Stage1.FermiCollar
