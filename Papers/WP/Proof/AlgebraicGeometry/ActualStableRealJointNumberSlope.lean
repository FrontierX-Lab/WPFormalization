import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberContinuation

/-! Shifted dilaton gives the slope of the physical one-mark continuation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open WP.External

variable {g : ℕ} (P : WP.PsiTheory) (h : WP.Stable g 0)

open Polynomial

local notation "N" => WP.dimension g 1
local notation "α" => (2 * Real.pi ^ 2)

include h in
theorem slope_sum :
    ∑ d ∈ Finset.range ((N) + 1), normalized P g [d] 0 *
      (4 * (derivative (mono d)).eval 0) = (2*(g:ℝ)-2) * normalized P g [] 0 := by
  have hd := shifted_dilaton_proof P g 0 h 0 ⟨le_rfl,y₀_pos⟩
  have hc : (complexity g 0 : ℝ) = 2*(g:ℝ)-2 := by
    unfold WP.Stable at h
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hc] at hd
  simp only [Nat.zero_add, List.replicate_zero, Complex.ofReal_zero] at hd
  rw [hd]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mono_slope]
  split <;> ring

include h in
theorem dimension_step : WP.dimension g 1 = WP.dimension g 0 + 1 := by
  unfold WP.dimension
  unfold WP.Stable at h
  omega

include h in
theorem continuation_slope :
    (derivative (continuation P g)).eval 0 =
      (2*(g:ℝ)-2) * boundaryVolumeModel P g 0 0 := by
  rw [continuation, derivative_C_mul, map_sum, eval_mul, eval_C, eval_finsetSum,
    closed_model, mul_left_comm (2*(g:ℝ)-2), ← slope_sum P h]
  have he : (4:ℝ)^(N) = (4:ℝ)^WP.dimension g 0 * 4 := by
    rw [dimension_step h, pow_succ]
  rw [he, mul_assoc, Finset.mul_sum  _ _ 4]
  apply congrArg (_ * ·)
  exact Finset.sum_congr rfl fun d _ => by rw [derivative_C_mul, eval_mul, eval_C]; ring

include h in
theorem first_term :
    (continuation P g).coeff 1 = (2*(g:ℝ)-2) * boundaryVolumeModel P g 0 0 := by
  have he := continuation_slope P h
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at he
  simpa using he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
