import Mathlib

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.Analysis.V5

/-- Exact retained-multiplier algebra plus the ordinary exponential tail bound. -/
lemma finite_model_exponential_error (h R C : ℝ) (hh : 0 < h) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (w T u v : ℂ) (hw : ‖w‖ ≤ C*h*R^2) (hu : ‖u‖ ≤ C*h*R^2)
    (hwres : ‖w-u‖ ≤ C*h*R^3) (hT : ‖T‖ ≤ C)
    (hT1 : ‖T-1‖ ≤ C*(R+1/h)) (hTres : ‖T-(1+v)‖ ≤ C*(R^2+R/h+1/h^2)) :
    ‖Complex.exp w*T-(1+u+v)‖ ≤ (C^3+2*C^2+C)*
      (h*R^3+h^2*R^4+R^2+R/h+1/h^2)*Real.exp (C*h*R^2) := by
  let Q := h*R^3+h^2*R^4+R^2+R/h+1/h^2
  let E := Real.exp (C*h*R^2)
  have hQ : 0 ≤ Q := by dsimp [Q];positivity
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hq1 : h*R^3 ≤ Q := by dsimp [Q];nlinarith [show 0 ≤ h^2*R^4 by positivity,show 0 ≤ R^2 by positivity,show 0 ≤ R/h by positivity,show 0 ≤ 1/h^2 by positivity]
  have hq2 : h^2*R^4 ≤ Q := by dsimp [Q];nlinarith [show 0 ≤ h*R^3 by positivity,show 0 ≤ R^2 by positivity,show 0 ≤ R/h by positivity,show 0 ≤ 1/h^2 by positivity]
  have hq3 : h*R^3+R^2 ≤ Q := by dsimp [Q];nlinarith [sq_nonneg R,show 0 ≤ h^2*R^4 by positivity,show 0 ≤ R/h by positivity,show 0 ≤ 1/h^2 by positivity]
  have hq4 : R^2+R/h+1/h^2 ≤ Q := by dsimp [Q];nlinarith [show 0 ≤ h*R^3 by positivity,show 0 ≤ h^2*R^4 by positivity]
  have hexp : ‖Complex.exp w-1-w‖ ≤ ‖w‖^2*Real.exp ‖w‖ := by
    have he := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
      Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,sub_add_eq_sub_sub] using he
  have h1 : ‖(Complex.exp w-1-w)*T‖ ≤ C^3*Q*E := by
    rw [norm_mul]
    calc
      _ ≤ (‖w‖^2*Real.exp ‖w‖)*C := mul_le_mul hexp hT (norm_nonneg _) (by positivity)
      _ ≤ ((C*h*R^2)^2*Real.exp (C*h*R^2))*C := by gcongr
      _ = C^3*(h^2*R^4)*E := by dsimp [E];ring
      _ ≤ _ := by gcongr
  have h2 : ‖(w-u)*T‖ ≤ C^2*Q*E := by
    rw [norm_mul]
    calc
      _ ≤ (C*h*R^3)*C := mul_le_mul hwres hT (norm_nonneg _) (by positivity)
      _ = C^2*(h*R^3) := by ring
      _ ≤ C^2*Q := mul_le_mul_of_nonneg_left hq1 (sq_nonneg C)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg C) hQ)]
  have h3 : ‖u*(T-1)‖ ≤ C^2*Q*E := by
    rw [norm_mul]
    calc
      _ ≤ (C*h*R^2)*(C*(R+1/h)) := mul_le_mul hu hT1 (norm_nonneg _) (by positivity)
      _ = C^2*(h*R^3+R^2) := by field_simp
      _ ≤ C^2*Q := mul_le_mul_of_nonneg_left hq3 (sq_nonneg C)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg C) hQ)]
  have h4 : ‖T-(1+v)‖ ≤ C*Q*E := by
    calc
      _ ≤ C*(R^2+R/h+1/h^2) := hTres
      _ ≤ C*Q := mul_le_mul_of_nonneg_left hq4 hC
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE (mul_nonneg hC hQ)]
  have he : Complex.exp w*T-(1+u+v) =
      ((Complex.exp w-1-w)*T+(w-u)*T)+u*(T-1)+(T-(1+v)) := by ring
  rw [he]
  calc
    _ ≤ (‖(Complex.exp w-1-w)*T‖+‖(w-u)*T‖)+‖u*(T-1)‖+‖T-(1+v)‖ := by
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (C^3*Q*E+C^2*Q*E)+C^2*Q*E+C*Q*E := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by dsimp [Q,E];ring

end WP.Analysis.V5
