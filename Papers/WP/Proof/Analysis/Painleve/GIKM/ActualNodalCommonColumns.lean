import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicStokesJumps

/-! The exact original adjacent Stokes factors from common normalized column lines. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix PainleveLowerActual

private lemma lowerStokes_zero : lowerStokes 0 = (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes]

private lemma upperStokes_zero : upperStokes 0 = (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

/-- If the two ordered lines agree, the adjacent unipotent connection is the identity. -/
theorem actualCyclicStokesJump_eq_one_of_common_columns {j : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (W : Mat2) (hW : W.det ≠ 0)
    (d e : Fin 2 → ℂ) (he : ∀ i, e i ≠ 0)
    (hdF : actualCyclicUpperFrame j x z = W * Matrix.diagonal d)
    (heF : actualCyclicUpperFrame (j + 1) x z = W * Matrix.diagonal e) :
    actualCyclicStokesJump j x = 1 := by
  have h := actualCyclicUpperFrame_eq_next_mul_jump j hx z
  rw [hdF, heF, mul_assoc] at h
  have hEq : Matrix.diagonal d = Matrix.diagonal e * actualCyclicStokesJump j x := by
    have hP := congrArg (fun A : Mat2 => W.adjugate * A) h
    simp only [← mul_assoc W.adjugate, Matrix.adjugate_mul, Matrix.smul_mul, one_mul] at hP
    ext i l
    have hi := congrArg (fun A : Mat2 => A i l) hP
    simp only [Matrix.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hW hi
  rcases actualCyclicStokesJump_triangular j x with hL | hU
  · let c := -actualLowerConnectionEntry j (kapaevRotation (-j) * x)
    have hc : actualCyclicStokesJump j x = lowerStokes c := hL.2
    rw [hc] at hEq ⊢
    have hi := congrArg (fun A : Mat2 => A 1 0) hEq
    simp [Matrix.mul_apply, Fin.sum_univ_two, lowerStokes] at hi
    have hzero : c = 0 := hi.resolve_left (he 1)
    rw [hzero, lowerStokes_zero]
  · let c := -actualLowerConnectionEntry j (kapaevRotation (-j) * x)
    have hc : actualCyclicStokesJump j x = upperStokes c := hU.2
    rw [hc] at hEq ⊢
    have hi := congrArg (fun A : Mat2 => A 0 1) hEq
    simp [Matrix.mul_apply, Fin.sum_univ_two, upperStokes] at hi
    have hzero : c = 0 := hi.resolve_left (he 0)
    rw [hzero, upperStokes_zero]

/-- A common nonsingular nodal frame with the two ordered column lines gives both original zeros. -/
theorem actualCyclicStokesAdjacentZeros_of_common_columns {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (z : ℂ) (W : Mat2) (hW : W.det ≠ 0)
    (c d e : Fin 2 → ℂ) (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0)
    (hneg : actualCyclicUpperFrame (-1) x z = W * Matrix.diagonal c)
    (hzero : actualCyclicUpperFrame 0 x z = W * Matrix.diagonal d)
    (hpos : actualCyclicUpperFrame 1 x z = W * Matrix.diagonal e) :
    actualCyclicStokesJump 0 x = 1 ∧ actualCyclicStokesJump (-1) x = 1 := by
  exact ⟨actualCyclicStokesJump_eq_one_of_common_columns hx z W hW d e he hzero hpos,
    actualCyclicStokesJump_eq_one_of_common_columns hx z W hW c d hd hneg hzero⟩

end WP.Analysis.PainleveKapaevActual
