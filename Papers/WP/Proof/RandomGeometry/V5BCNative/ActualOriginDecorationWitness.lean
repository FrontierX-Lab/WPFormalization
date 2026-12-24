import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDefect
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullContactFan

/-! An independent fourth horocycle scale provides an explicit nonzero determinant witness
once three original ideal directions are fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups Matrix

namespace WP.V5.Brownian.BC

/-- The exact determinant of the quadratic forms evaluated on the first three lower rows. -/
theorem actual_origin_three_row_quadratic_det (c d : Fin 3 → ℝ) :
    Matrix.det (fun i => ![(c i)^2,c i*d i,(d i)^2] : Matrix (Fin 3) (Fin 3) ℝ) =
      (c 0*d 1 - d 0*c 1) * (c 0*d 2 - d 0*c 2) * (c 1*d 2 - d 1*c 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ring

private def actualContactFourthScaleMatrix (M : Fin 4 → SL(2, ℝ)) (s : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let A := M (Fin.last 3)
  (actualOriginFourContactMatrix M).updateRow (Fin.last 3)
    ![(s * A 1 0)^2,(s * A 1 0) * (s * A 1 1),(s * A 1 1)^2,1]

private theorem actual_contact_fourth_scale_zero_det (M : Fin 4 → SL(2, ℝ)) :
    (actualContactFourthScaleMatrix M 0).det =
      Matrix.det (fun i : Fin 3 => ![(M i.castSucc 1 0)^2,
        M i.castSucc 1 0 * M i.castSucc 1 1,(M i.castSucc 1 1)^2] :
          Matrix (Fin 3) (Fin 3) ℝ) := by
  let T := actualContactFourthScaleMatrix M 0
  have hRow (j : Fin 4) : T (Fin.last 3) j = (![0,0,0,1] : Fin 4 → ℝ) j := by
    simp only [T,actualContactFourthScaleMatrix,Matrix.updateRow_self,zero_mul,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hMinor : T.submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove =
      (fun i : Fin 3 => ![(M i.castSucc 1 0)^2,
        M i.castSucc 1 0 * M i.castSucc 1 1,(M i.castSucc 1 1)^2] :
          Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply,Fin.succAbove_last_apply,T,actualContactFourthScaleMatrix]
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
    fin_cases j <;> rfl
  change T.det = _
  rw [Matrix.det_succ_row T (Fin.last 3),Fin.sum_univ_four]
  have hLast : (3 : Fin 4) = Fin.last 3 := rfl
  rw [hLast,hRow,hRow,hRow,hRow,hMinor]
  norm_num [Fin.last]

private theorem actual_contact_fourth_scale_det (M : Fin 4 → SL(2, ℝ)) (s : ℝ) :
    (actualContactFourthScaleMatrix M s).det =
      s ^ 2 * actualOriginFourContactDefect M +
        (1 - s ^ 2) * (actualContactFourthScaleMatrix M 0).det := by
  let F := actualOriginFourContactMatrix M
  let A := M (Fin.last 3)
  let v := F (Fin.last 3)
  let w : Fin 4 → ℝ := ![0,0,0,1]
  have hw : F.updateRow (Fin.last 3) w = actualContactFourthScaleMatrix M 0 := by
    simp only [actualContactFourthScaleMatrix,F,w,zero_mul,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hRow : ![(s * A 1 0)^2,(s * A 1 0) * (s * A 1 1),(s * A 1 1)^2,1] =
      s ^ 2 • v + (1 - s ^ 2) • w := by
    funext j
    fin_cases j <;> simp [v,w,F,A,actualOriginFourContactMatrix] <;> ring
  have hV : F.updateRow (Fin.last 3) v = F := Matrix.updateRow_eq_self _ _
  change (F.updateRow (Fin.last 3) ![(s * A 1 0)^2,
    (s * A 1 0) * (s * A 1 1),(s * A 1 1)^2,1]).det = _
  rw [hRow,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,hV,hw]
  rfl

/-- The SL frame realizing a positive physical change in the horocycle scale. -/
def actualOriginDecorationScaleSL (s : ℝ) (hs : s ≠ 0) : SL(2, ℝ) :=
  ⟨!![s⁻¹,0;0,s],by simp [Matrix.det_fin_two,inv_mul_cancel₀ hs]⟩

private theorem actual_contact_fourth_scale_matrix_realized (M : Fin 4 → SL(2, ℝ))
    (s : ℝ) (hs : s ≠ 0) :
    actualOriginFourContactMatrix (Fin.snoc (fun j : Fin 3 => M j.castSucc)
      (actualOriginDecorationScaleSL s hs * M (Fin.last 3))) =
        actualContactFourthScaleMatrix M s := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [actualContactFourthScaleMatrix,Matrix.updateRow_self]
    simp only [actualOriginFourContactMatrix,Fin.snoc_last]
    have hRow (k : Fin 2) : (actualOriginDecorationScaleSL s hs * M (Fin.last 3)) 1 k =
        s * M (Fin.last 3) 1 k := by
      simp [actualOriginDecorationScaleSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
        Fin.sum_univ_two]
    rw [hRow,hRow]
  · rw [actualContactFourthScaleMatrix,Matrix.updateRow_ne (Fin.castSucc_ne_last k)]
    simp only [actualOriginFourContactMatrix,Fin.snoc_castSucc]

/-- If four actual contact rows are coplanar and the first three ideal directions are distinct,
every nontrivial positive independent fourth decoration scale breaks their contact determinant. -/
theorem actual_origin_four_contact_defect_nonzero_of_independent_fourth_scale
    (M : Fin 4 → SL(2, ℝ))
    (h01 : M 0 1 0 * M 1 1 1 - M 0 1 1 * M 1 1 0 ≠ 0)
    (h02 : M 0 1 0 * M 2 1 1 - M 0 1 1 * M 2 1 0 ≠ 0)
    (h12 : M 1 1 0 * M 2 1 1 - M 1 1 1 * M 2 1 0 ≠ 0)
    (hContact : actualOriginFourContactDefect M = 0) (s : ℝ) (hs : 0 < s) (hs₁ : s ≠ 1) :
    actualOriginFourContactDefect (Fin.snoc (fun j : Fin 3 => M j.castSucc)
      (actualOriginDecorationScaleSL s hs.ne' * M (Fin.last 3))) ≠ 0 := by
  have h₀ : (actualContactFourthScaleMatrix M 0).det ≠ 0 := by
    rw [actual_contact_fourth_scale_zero_det,actual_origin_three_row_quadratic_det
      (fun i : Fin 3 => M i.castSucc 1 0) (fun i : Fin 3 => M i.castSucc 1 1)]
    exact mul_ne_zero (mul_ne_zero h01 h02) h12
  have hS : 1 - s ^ 2 ≠ 0 := by
    intro he
    apply hs₁
    apply (sq_eq_sq₀ hs.le zero_le_one).mp
    linarith only [he]
  unfold actualOriginFourContactDefect
  rw [actual_contact_fourth_scale_matrix_realized M s hs.ne',actual_contact_fourth_scale_det,
    hContact,mul_zero,zero_add]
  exact mul_ne_zero hS h₀

private theorem origin_site_row_square_ne_zero (A : SL(2, ℝ)) :
    (A 1 0)^2 + (A 1 1)^2 ≠ 0 := by
  intro he
  have h := originKleinDecoration_pos A
  simp only [originKleinDecoration,he,div_zero,lt_irrefl] at h

/-- The original ideal-pole separation is exactly the squared lower-row minor pairing. -/
theorem actual_origin_ideal_pole_pairing (M N : SL(2, ℝ)) :
    1 - (originKleinPole M * star (originKleinPole N)).re =
      2 * (M 1 0*N 1 1 - M 1 1*N 1 0)^2 /
        (((M 1 0)^2 + (M 1 1)^2) * ((N 1 0)^2 + (N 1 1)^2)) := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,originKleinPole]
  field_simp [origin_site_row_square_ne_zero M,origin_site_row_square_ne_zero N]
  ring

/-- Distinct true original ideal cusps give a nonzero lower-row minor. -/
theorem actual_origin_nonzero_lower_row_minor_of_distinct_poles (M N : SL(2, ℝ))
    (h : originKleinPole M ≠ originKleinPole N) : M 1 0*N 1 1 - M 1 1*N 1 0 ≠ 0 := by
  intro he
  have hPair := actual_origin_ideal_pole_pairing M N
  rw [he,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,zero_div] at hPair
  exact h (actual_null_ideal_eq_of_zero (originKleinPole M) (originKleinPole N)
    (originKleinPole_norm M) (originKleinPole_norm N) hPair).symm

/-- Independently rescaling the fourth actual decoration repairs a coincident contact
for any three distinct original ideal directions, at every positive scale other than one. -/
theorem actual_origin_four_contact_nonzero_rescale_of_distinct_poles (M : Fin 4 → SL(2, ℝ))
    (h01 : originKleinPole (M 0) ≠ originKleinPole (M 1))
    (h02 : originKleinPole (M 0) ≠ originKleinPole (M 2))
    (h12 : originKleinPole (M 1) ≠ originKleinPole (M 2))
    (hContact : actualOriginFourContactDefect M = 0) (s : ℝ) (hs : 0 < s) (hs₁ : s ≠ 1) :
    actualOriginFourContactDefect (Fin.snoc (fun j : Fin 3 => M j.castSucc)
      (actualOriginDecorationScaleSL s hs.ne' * M (Fin.last 3))) ≠ 0 :=
  actual_origin_four_contact_defect_nonzero_of_independent_fourth_scale M
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h01)
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h02)
    (actual_origin_nonzero_lower_row_minor_of_distinct_poles _ _ h12) hContact s hs hs₁

end WP.V5.Brownian.BC
