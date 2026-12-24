import Papers.WP.Proof.Geometry.DiagonalTraceBounds

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

private theorem zero_of_parabolic_trace_bounds (x u : ℝ) (hx : x^2=4)
    (hplus : 2 ≤ |x+u|) (hminus : 2 ≤ |x-u|) (hu : u^2 < 4) : u=0 := by
  have hp : 0 ≤ u^2+2*x*u := by nlinarith [sq_abs (x+u)]
  have hm : 0 ≤ u^2-2*x*u := by nlinarith [sq_abs (x-u)]
  have hh := mul_nonneg hp hm
  have he := congrArg (fun t : ℝ => t*u^2) hx
  have hneg : 0 ≤ u^2*(u^2-16) := by nlinarith
  nlinarith [sq_nonneg u]

/-- Two signed parabolic matrices in a free group commute at the small
trace-defect scale. The statement uses actual matrix products and does not
assume a parabolic subgroup or common fixed point. -/
theorem commute_parabolic_of_small_defect (A B : SL(2, ℝ))
    (hA : A 1 0 = 0) (hAdiag : A 0 0 = A 1 1)
    (hBtrace : (Matrix.trace B.val)^2 = 4)
    (hplus : 2 ≤ |Matrix.trace (A*B).val|)
    (hminus : 2 ≤ |Matrix.trace (A⁻¹*B).val|)
    (hsmall : |Matrix.trace (A*B*A⁻¹*B⁻¹).val - 2| < 4) : Commute A B := by
  have hdetA := A.property
  rw [Matrix.det_fin_two, hA, ← hAdiag] at hdetA
  have haa : (A 0 0)^2=1 := by nlinarith
  have htplus : Matrix.trace (A*B).val = A 0 0 * Matrix.trace B.val + A 0 1 * B 1 0 := by
    change Matrix.trace (A.val*B.val) = _
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hA, ← hAdiag]
    ring
  have htminus : Matrix.trace (A⁻¹*B).val = A 0 0 * Matrix.trace B.val - A 0 1 * B 1 0 := by
    change Matrix.trace (Matrix.adjugate A.val*B.val) = _
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    dsimp
    rw [hA, ← hAdiag]
    ring
  have hcomm : Matrix.trace (A*B*A⁻¹*B⁻¹).val - 2 = (A 0 1 * B 1 0)^2 := by
    rw [trace_commutator_sub_two]
    simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA, ← hAdiag]
    ring
  rw [htplus] at hplus
  rw [htminus] at hminus
  rw [hcomm, abs_of_nonneg (sq_nonneg _)] at hsmall
  have hx : (A 0 0 * Matrix.trace B.val)^2=4 := by rw [mul_pow, haa, hBtrace]; norm_num
  have hu : A 0 1 * B 1 0=0 := zero_of_parabolic_trace_bounds _ _ hx hplus hminus hsmall
  have hdetB := B.property
  rw [Matrix.det_fin_two] at hdetB
  have hupper : A 0 1 * (B 0 0 - B 1 1)=0 := by
    rcases mul_eq_zero.mp hu with ha | hb
    · simp [ha]
    · have he : B 0 0 = B 1 1 := by
        rw [Matrix.trace_fin_two] at hBtrace
        rw [hb, mul_zero, sub_zero] at hdetB
        nlinarith [sq_nonneg (B 0 0-B 1 1)]
      simp [he]
  show A*B=B*A
  apply Subtype.ext
  change A.val*B.val=B.val*A.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, hA, ← hAdiag]
  all_goals nlinarith

end WP.Geometry.HyperbolicMargulis
