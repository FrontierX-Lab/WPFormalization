import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedCurrent

/-! A polynomial estimate for the moving half-frame in the actual cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups Matrix.Norms.Elementwise
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Reflection

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

theorem product_estimate (A B : Mat) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity : 0 ≤ 2 * ‖A‖ * ‖B‖)).mpr
  intro i j
  have h (k : Fin 2) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.mul_apply,Fin.sum_univ_two,two_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem mirror_estimate (X : Mat) : ‖mirror X‖ ≤ ‖X‖ := by
  rw [mirror_entries]
  apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,Matrix.cons_val_one,norm_neg] <;>
    exact Matrix.norm_entry_le_entrywise_sup_norm X

theorem inverse_estimate (A : SL₂) : ‖(A⁻¹).val‖ ≤ ‖A.val‖ := by
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  apply (Matrix.norm_le_iff (norm_nonneg A.val)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta,Fin.mk_one,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,Matrix.cons_val_one,norm_neg] <;>
    exact Matrix.norm_entry_le_entrywise_sup_norm A.val

theorem turn_estimate (θ : ℝ) : ‖turn θ‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [turn,Real.norm_eq_abs,
    Real.abs_sin_le_one,Real.abs_cos_le_one]

theorem reflected_estimate (A : SL₂) (X : Mat) :
    ‖mirror (act (proj A) X)‖ ≤ 4 * ‖A.val‖ ^ 2 * ‖X‖ := by
  rw [act_proj]
  refine (mirror_estimate _).trans ((product_estimate _ _).trans ?_)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (product_estimate A.val X) zero_le_two)
    (inverse_estimate A) (norm_nonneg _) (by positivity)) (le_of_eq ?_)
  ring

end Physical.Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
