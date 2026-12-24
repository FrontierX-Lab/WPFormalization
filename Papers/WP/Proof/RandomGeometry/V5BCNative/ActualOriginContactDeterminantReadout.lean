import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDecorationWitness

/-! Three original contacts turn the four-contact determinant into the exact residual
of the fourth physical horocycle against their common affine support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups Matrix

namespace WP.V5.Brownian.BC

/-- Evaluation of a physical affine support after clearing the horocycle denominator. -/
def actualOriginAffineLowerRow (a b c : ℝ) (u v : ℝ) : ℝ :=
  (a-c) * u^2 - 2*b*u*v + (a+c) * v^2

set_option maxHeartbeats 1800000 in
-- The column operation keeps the genuine three-site minor and exact fourth contact residual.
/-- For three actual contacts of one affine support, the determinant is their genuine
three-row minor times the normalized residual of the fourth original site. -/
theorem actual_origin_four_contact_defect_eq_fourth_residual (M : Fin 4 → SL(2, ℝ))
    (a b c : ℝ) (hContact : ∀ i : Fin 3, originKleinDecoration (M i.castSucc) =
      a + b * (originKleinPole (M i.castSucc)).re + c * (originKleinPole (M i.castSucc)).im) :
    let u (i : Fin 3) := M i.castSucc 1 0
    let v (i : Fin 3) := M i.castSucc 1 1
    let A := M (Fin.last 3)
    actualOriginFourContactDefect M =
      (1 - actualOriginAffineLowerRow a b c (A 1 0) (A 1 1) / 2) *
        ((u 0*v 1 - v 0*u 1) * (u 0*v 2 - v 0*u 2) * (u 1*v 2 - v 1*u 2)) := by
  intro u v A
  let F := actualOriginFourContactMatrix M
  let w : Fin 4 → ℝ := ![-(a-c)/2,b,-(a+c)/2,1]
  let K := F.updateCol (Fin.last 3) (fun i => ∑ j, (w j) • F i j)
  have hDet : K.det = actualOriginFourContactDefect M := by
    rw [show K.det = (w (Fin.last 3)) • F.det from Matrix.det_updateCol_sum F (Fin.last 3) w]
    change (1 : ℝ) * F.det = _
    simp only [one_mul,F,actualOriginFourContactDefect]
  have hLast (i : Fin 4) : K i (Fin.last 3) =
      1 - actualOriginAffineLowerRow a b c (M i 1 0) (M i 1 1) / 2 := by
    simp only [K,Matrix.updateCol_self,Fin.sum_univ_four,smul_eq_mul,F,w,
      actualOriginFourContactMatrix,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
      actualOriginAffineLowerRow]
    ring
  have hZero (i : Fin 3) : K i.castSucc (Fin.last 3) = 0 := by
    have hQ : 2 = actualOriginAffineLowerRow a b c (M i.castSucc 1 0) (M i.castSucc 1 1) :=
      (actual_origin_site_affine_contact_iff _ a b c).mp (hContact i)
    rw [hLast,←hQ]
    norm_num
  have hMinor : K.submatrix (Fin.last 3).succAbove (Fin.last 3).succAbove =
      (fun i : Fin 3 => ![(u i)^2,u i * v i,(v i)^2] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply,Fin.succAbove_last_apply,K]
    rw [Matrix.updateCol_ne (Fin.castSucc_ne_last j)]
    fin_cases j <;> rfl
  have h₀ := hZero 0
  have h₁ := hZero 1
  have h₂ := hZero 2
  change K 0 (Fin.last 3) = 0 at h₀
  change K 1 (Fin.last 3) = 0 at h₁
  change K 2 (Fin.last 3) = 0 at h₂
  rw [←hDet,Matrix.det_succ_column K (Fin.last 3),Fin.sum_univ_four,h₀,h₁,h₂]
  have he : (3 : Fin 4) = Fin.last 3 := rfl
  rw [he,hLast,hMinor,actual_origin_three_row_quadratic_det]
  norm_num [A,Fin.last]

end WP.V5.Brownian.BC
