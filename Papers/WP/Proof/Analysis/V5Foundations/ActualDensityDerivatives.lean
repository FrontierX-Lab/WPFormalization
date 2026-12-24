import Papers.WP.Proof.Analysis.ParameterRegular
/-! Literal second stationary moment and the complete quantitative density
comparison, retaining the origin in the half-open physical interval. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsDensityProof
open MeasureTheory Set

lemma stationary_second_moment_literal (Y : ℝ) :
    Analysis.stationaryWeighted (fun s => s^2) (deriv X) Y (T Y) =
      ∫ s : ℝ in (0)..1, s^2*a (T Y-Delta Y*s^2) := by
  rw [Analysis.stationaryWeighted_real_integral _ (by fun_prop) _ X_differentiable.deriv.continuous]
  rfl

theorem density_derivative_comparison_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    let Q₂ := ∫ s : ℝ in (0)..1, s^2*a (T Y-Delta Y*s^2)
    0 < Q₂ ∧ deriv J Y = (1-deriv T Y)*Q₂ ∧
      deriv J Y ≤ 2*a Y/3 ∧
      deriv beta Y = (a Y*J Y-XR Y*deriv J Y)/(J Y)^2 ∧
      a Y/(3*J Y) ≤ deriv beta Y ∧ 0 < deriv beta Y := by
  let Q₂ : ℝ := ∫ s : ℝ in (0)..1, s^2*a (T Y-Delta Y*s^2)
  change 0 < Q₂ ∧ deriv J Y = (1-deriv T Y)*Q₂ ∧
    deriv J Y ≤ 2*a Y/3 ∧
    deriv beta Y = (a Y*J Y-XR Y*deriv J Y)/(J Y)^2 ∧
    a Y/(3*J Y) ≤ deriv beta Y ∧ 0 < deriv beta Y
  have hD := Delta_pos Y hY
  have hJ := J_pos Y hY
  have ha := a_pos Y hY
  have hI := action_integral_square Y (T Y) (hY.2.trans (stationary_root_proof Y hY).1.1)
  change action Y=2*Delta Y*Real.sqrt (Delta Y)*Q₂ at hI
  have hQ : 0 < Q₂ := by
    have hact := action_pos Y hY
    rw [hI] at hact
    exact (mul_pos_iff_of_pos_left (show 0 < 2*Delta Y*Real.sqrt (Delta Y) by positivity)).mp hact
  have hJder : deriv J Y = (1-deriv T Y)*Q₂ := by
    rw [Analysis.J_deriv_interior Y hY,stationary_second_moment_literal]
  have hJu := Analysis.J_deriv_upper_interior Y hY
  have hbder := (Analysis.beta_hasDerivAt_interior Y hY).deriv
  have hblo : a Y/(3*J Y) ≤ deriv beta Y := by
    rw [hbder]
    apply (le_div_iff₀ (sq_pos_of_pos hJ)).2
    have he : a Y/(3*J Y)*(J Y)^2 = a Y*J Y/3 := by field_simp
    rw [he]
    have hx := XR_nonneg_interior Y hY
    have hJx := Analysis.J_sub_XR_pos_interior Y hY
    have hu := mul_le_mul_of_nonneg_left hJu hx
    have hp := mul_pos ha hJx
    nlinarith
  exact ⟨hQ,hJder,hJu,hbder,hblo,(div_pos ha (by positivity)).trans_le hblo⟩

end WP.V5.FoundationsDensityProof
