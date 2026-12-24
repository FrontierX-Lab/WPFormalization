import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralCompact

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry
open Set

/-- Complete original R.9, with both inequalities and all stable types. -/
theorem cusp_penalty_central_proved (P : PsiTheory) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, ∀ h r : ℕ, 1 ≤ r → 1 ≤ complexity h r →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      truncatedMarkedF P h r theta x ≤
        Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) ∧
      Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) ≤
        C ^ (complexity h r) * (4 : ℝ) ^ (-(h : ℤ)) *
          Real.Gamma ((complexity h r : ℝ) + 1) := by
  obtain ⟨C,hC,hbound⟩ := CentralBridge.compact_bound P
  refine ⟨C,xCritical/2,hC,half_pos Analysis.xCritical_pos_parameter,
    half_lt_self Analysis.xCritical_pos_parameter,?_⟩
  intro x hx h r hr hd theta htheta
  have hxi : x ∈ Ico (0 : ℝ) xCritical :=
    ⟨(half_pos Analysis.xCritical_pos_parameter).le.trans hx.1.le,hx.2⟩
  have hy : x * Real.exp (-1) < xCritical :=
    (mul_le_mul_of_nonneg_right hx.2.le (Real.exp_pos _).le).trans_lt
      CentralBridge.compact_point_mem.2
  exact ⟨CentralBridge.truncated_le P h r hr hd theta htheta.1 x hxi.1 hy,
    hbound x hxi h r hr hd theta htheta⟩

end WP.V5.DenseGeometry
