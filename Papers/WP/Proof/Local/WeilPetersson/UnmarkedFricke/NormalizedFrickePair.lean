import Papers.WP.Proof.Geometry.HyperbolicAxis
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! The normalized matrix of one axial holonomy and a second upper entry
fix the conjugating frame in the original projective group. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

/-- A diagonal frame adjustment multiplies the upper entry by the
exact inverse exponential of the adjustment parameter. -/
theorem axial_diagonal_frame_upper_entry (L : ℝ) (B : SL(2, ℝ)) :
    ((D L)⁻¹ * B * D L) 0 1 = Real.exp (-L) * B 0 1 := by
  let A := (D L)⁻¹ * B * D L
  have h : D L * A = B * D L := by dsimp [A]; group
  have he := congrArg (fun C : SL(2, ℝ) => C.val 0 1) h
  change ((D L).val * A.val) 0 1 = (B.val * (D L).val) 0 1 at he
  have he' : Real.exp (L / 2) * A 0 1 = B 0 1 * Real.exp (-L / 2) := by
    simpa [WP.Geometry.HyperbolicModel.Axial.diagonal,
      Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,
      neg_div,Real.exp_neg] using he
  change A 0 1 = _
  calc
    A 0 1 = (B 0 1 * Real.exp (-L / 2)) / Real.exp (L / 2) :=
      (eq_div_iff (Real.exp_ne_zero (L / 2))).mpr (by rw [mul_comm (A 0 1),he'])
    _ = Real.exp (-L) * B 0 1 := by
      rw [div_eq_mul_inv,← Real.exp_neg,mul_assoc,← Real.exp_add,
        show -L / 2 + -(L / 2) = -L by ring,mul_comm]

private theorem axial_diagonal_commutant_offDiagonal_zero (L : ℝ) (hL : 0 < L)
    (A : SL(2, ℝ)) (h : D L * A = A * D L) : A 0 1 = 0 ∧ A 1 0 = 0 := by
  have hStrict : Real.exp (-L / 2) < Real.exp (L / 2) :=
    Real.exp_lt_exp.mpr (by linarith only [hL])
  have hUpper := congrArg (fun B : SL(2, ℝ) => B.val 0 1) h
  change ((D L).val * A.val) 0 1 = (A.val * (D L).val) 0 1 at hUpper
  have hLower := congrArg (fun B : SL(2, ℝ) => B.val 1 0) h
  change ((D L).val * A.val) 1 0 = (A.val * (D L).val) 1 0 at hLower
  have hUpper' : Real.exp (L / 2) * A 0 1 = A 0 1 * Real.exp (-L / 2) := by
    simpa [WP.Geometry.HyperbolicModel.Axial.diagonal,
      Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,
      neg_div,Real.exp_neg] using hUpper
  have hLower' : Real.exp (-L / 2) * A 1 0 = A 1 0 * Real.exp (L / 2) := by
    simpa [WP.Geometry.HyperbolicModel.Axial.diagonal,
      Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,
      neg_div,Real.exp_neg] using hLower
  have hu : (Real.exp (L / 2) - Real.exp (-L / 2)) * A 0 1 = 0 := by
    linear_combination hUpper'
  have hl : (Real.exp (L / 2) - Real.exp (-L / 2)) * A 1 0 = 0 := by
    linear_combination -hLower'
  exact ⟨(mul_eq_zero.mp hu).resolve_left (sub_pos.mpr hStrict).ne',
    (mul_eq_zero.mp hl).resolve_left (sub_pos.mpr hStrict).ne'⟩

/-- Positive oriented axial diagonal forms have equal physical translation
length, and their actual projective change of frame is diagonal. -/
theorem projective_axial_frame_diagonal (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (A : SL(2, ℝ)) (hDiagonal : (D L : PSL2) = (A * D M * A⁻¹ : SL(2, ℝ))) :
    L = M ∧ A 0 1 = 0 ∧ A 1 0 = 0 := by
  have hD : D L = A * D M * A⁻¹ := by
    rcases sl_mk_eq_sign (D L) (A * D M * A⁻¹) hDiagonal with h | h
    · exact h
    · have ht := congrArg (fun N : SL(2, ℝ) => Matrix.trace N.val) h
      rw [trace_diagonal,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,trace_conjugate,
        trace_diagonal] at ht
      linarith only [ht,Real.cosh_pos (L / 2),Real.cosh_pos (M / 2)]
  have he : L = M := by
    have h := congrArg translationLength hD
    simpa only [translationLength_diagonal,translationLength_conjugate_diagonal,
      abs_of_pos hL,abs_of_pos hM] using h
  refine ⟨he,?_⟩
  subst M
  have hComm : D L * A = A * D L := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (fun N : SL(2, ℝ) => N*A) hD
  exact axial_diagonal_commutant_offDiagonal_zero L hL A hComm

/-- A diagonal change of actual frame commutes with each oriented axial dilation. -/
theorem axial_diagonal_commute_of_offDiagonal_zero (L : ℝ) (A : SL(2, ℝ))
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) : Commute A (D L) := by
  apply Subtype.ext
  change A.val * (D L).val = (D L).val * A.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.diagonal_apply,Matrix.mul_apply,Fin.sum_univ_two,
      h01,h10,mul_comm]

/-- Two oriented axial diagonal pairs whose auxiliary upper entries have unit
absolute value cannot have distinct normalized projective frames. -/
theorem normalized_axial_pair_projective_conjugator_eq_one
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (A B C : SL(2, ℝ))
    (hDiagonal : (D L : PSL2) = (A * D M * A⁻¹ : SL(2, ℝ)))
    (hSecond : (B : PSL2) = (A * C * A⁻¹ : SL(2, ℝ)))
    (hB : |B 0 1| = 1) (hC : |C 0 1| = 1) : (A : PSL2) = 1 := by
  obtain ⟨_,h01,h10⟩ := projective_axial_frame_diagonal L M hL hM A hDiagonal
  have hEntry : |(B * A) 0 1| = |(A * C) 0 1| := by
    calc
      |(B * A) 0 1| = |((A * C * A⁻¹) * A) 0 1| := by
        rcases sl_mk_eq_sign B (A * C * A⁻¹) hSecond with h | h
        · rw [h]
        · rw [h]
          simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,
            neg_mul,Matrix.neg_apply,abs_neg]
      _ = |(A * C) 0 1| := by rw [mul_assoc (A*C),inv_mul_cancel,mul_one]
  have hAbs : |A 1 1| = |A 0 0| := by
    simpa [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      h01,abs_mul,hB,hC] using hEntry
  have hDet := A.property
  rw [Matrix.det_fin_two] at hDet
  simp only [h01,zero_mul,sub_zero] at hDet
  have hEq : A 1 1 = A 0 0 := by
    rcases abs_eq_abs.mp hAbs with h | h
    · exact h
    · rw [h] at hDet
      nlinarith only [hDet,sq_nonneg (A 0 0)]
  have hSq : A 0 0 ^ 2 = 1 := by rw [pow_two]; simpa only [hEq] using hDet
  rcases sq_eq_one_iff.mp hSq with h | h
  · have hId : A = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h,hEq,h01,h10]
    rw [hId]
    rfl
  · have hNeg : A = -1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h,hEq,h01,h10]
    rw [hNeg]
    exact projective_class_neg_eq 1

end WP.V5.Local.BorderedSource
