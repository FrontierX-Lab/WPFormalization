import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CommonFixedLine
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeNormalForms

/-! Noncommuting actual axial pairs have a nonzero normalizing entry
in their oriented axial frame. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

/-- In a discrete projective group, an actual noncommuting auxiliary lift of
positive trace has nonzero upper entry in the positive oriented diagonal frame. -/
theorem actual_discrete_axial_pair_upper_ne_zero (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (L : ℝ) (hL : 0 < L) (B : SL(2, ℝ)) (hA : (D L : PSL2) ∈ Γ) (hB : (B : PSL2) ∈ Γ)
    (hBTrace : 2 ≤ Matrix.trace B.val) (hNoncommute : ¬ Commute (D L : PSL2) (B : PSL2)) :
    B 0 1 ≠ 0 := by
  intro hUpper
  let A := (D L)⁻¹
  have hATrace : Matrix.trace A.val = Matrix.trace (D L).val := by
    change Matrix.trace (Matrix.adjugate (D L).val) = Matrix.trace (D L).val
    simp [Matrix.trace_fin_two,Matrix.adjugate_fin_two,add_comm]
  have hA' : 2 < Matrix.trace A.val := by
    rw [hATrace,trace_diagonal]
    have h := Real.one_lt_cosh.mpr (half_pos hL).ne'
    linarith only [h]
  have hLen : 0 < traceLength A := traceLength_pos A (by rwa [abs_of_pos (zero_lt_two.trans hA')])
  obtain ⟨Q,hQ⟩ := normal_form_of_trace_pos A hA'
  have hProd : A * Q = Q * D (traceLength A) :=
    (congrArg (fun C : SL(2, ℝ) => C * Q) hQ).trans (by group)
  have hEntry := congrArg (fun C : SL(2, ℝ) => C.val 0 0) hProd
  change (Matrix.adjugate (D L).val * Q.val) 0 0 =
    (Q.val * (D (traceLength A)).val) 0 0 at hEntry
  rw [Matrix.adjugate_fin_two] at hEntry
  have he : (Real.exp (L / 2))⁻¹ * Q 0 0 = Q 0 0 * Real.exp (traceLength A / 2) := by
    simpa [WP.Geometry.HyperbolicModel.Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two]
      using hEntry
  have hEx : (Real.exp (L / 2))⁻¹ < Real.exp (traceLength A / 2) := by
    rw [← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by linarith only [hL,hLen])
  have hQ₀ : Q 0 0 = 0 := by
    have hz : ((Real.exp (L / 2))⁻¹ - Real.exp (traceLength A / 2)) * Q 0 0 = 0 := by
      linear_combination he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hEx.ne)
  have hLine : B.val.mulVec (firstColumn Q) = (B 1 1) • firstColumn Q := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,firstColumn,hQ₀,hUpper,smul_eq_mul]
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hQAm : q (D L) ∈ Γ := hA
  have hAm : q A ∈ Γ := by
    rw [show q A = (q (D L))⁻¹ by simp only [A,map_inv]]
    exact Γ.inv_mem hQAm
  have hComm := commute_of_preserved_positive_line Γ A B Q hAm hB hBTrace (Or.inl ⟨hQ,hLen⟩) _ hLine
  have h := hComm.inv_left.map q
  apply hNoncommute
  change Commute (q (D L)) (q B)
  simpa only [A,inv_inv] using h

end WP.V5.Local.BorderedSource
