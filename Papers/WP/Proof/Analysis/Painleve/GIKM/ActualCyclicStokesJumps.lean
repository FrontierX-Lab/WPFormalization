import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameOverlap
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDegenerateStokesProduct

/-! The literal triangular Stokes transitions of the actual entire frames
around the same fixed regular Painlevé solution. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix
open PainleveInfinityActual PainleveLowerActual PainleveVerticalActual

private lemma lowerStokes_mul_neg (s : ℂ) : lowerStokes s * lowerStokes (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerStokes, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sigma1_lowerStokes_mul_sigma1 (s : ℂ) :
    sigma1 * lowerStokes s * sigma1 = upperStokes s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerStokes, upperStokes, sigma1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The original lower connection, expressed in the column order at the
actual lifted ray and oriented from the lower to the upper sector. -/
def actualCyclicStokesJump (j : ℤ) (x : ℂ) : Mat2 :=
  let J := kapaevEigenvectorRotation (-j)
  J * lowerStokes (-actualLowerConnectionEntry j (kapaevRotation (-j) * x)) * J

/-- The original jump is lower triangular when the lifted rotation keeps
the columns in order and upper triangular when it exchanges them. -/
theorem actualCyclicStokesJump_triangular (j : ℤ) (x : ℂ) :
    (kapaevPhaseSign (-j) = 1 ∧ actualCyclicStokesJump j x =
      lowerStokes (-actualLowerConnectionEntry j (kapaevRotation (-j) * x))) ∨
    (kapaevPhaseSign (-j) = -1 ∧ actualCyclicStokesJump j x =
      upperStokes (-actualLowerConnectionEntry j (kapaevRotation (-j) * x))) := by
  rcases kapaevEigenvectorRotation_cases (-j) with ⟨hs, hJ⟩ | ⟨hs, hJ⟩
  · exact Or.inl ⟨hs, by simp [actualCyclicStokesJump, hJ]⟩
  · exact Or.inr ⟨hs, by simp [actualCyclicStokesJump, hJ, sigma1_lowerStokes_mul_sigma1]⟩

/-- The exact same entire spectral frames are related by this constant
matrix at every spectral value. -/
theorem actualCyclicUpperFrame_eq_lower_mul_jump (j : ℤ) (x lam : ℂ) :
    actualCyclicUpperFrame j x lam =
      actualCyclicLowerFrame j x lam * actualCyclicStokesJump j x := by
  let J := kapaevEigenvectorRotation (-j)
  let xj := kapaevRotation (-j) * x
  let μ := kapaevRotation (-j) ^ 3 * lam
  let s := actualLowerConnectionEntry j xj
  have hJ : J * J = 1 := kapaevEigenvectorRotation_sq (-j)
  have h : actualLowerEntireMatrix j xj μ = actualEntireMatrix j xj μ * lowerStokes s :=
    (actualLowerConnection_matches j xj μ).trans
      (congrArg (fun C => actualEntireMatrix j xj μ * C) (actualLowerConnection_unipotent j xj))
  unfold actualCyclicUpperFrame actualCyclicLowerFrame rotateActualEntireFrame actualCyclicStokesJump
  change _ • (_ * actualEntireMatrix j xj μ * J) =
    (_ • (_ * actualLowerEntireMatrix j xj μ * J)) * (J * lowerStokes (-s) * J)
  rw [h, Matrix.smul_mul]
  congr 1
  simp only [mul_assoc]
  rw [← mul_assoc J J, hJ, one_mul, ← mul_assoc (lowerStokes s), lowerStokes_mul_neg, one_mul]

/-- By the proved neighboring-sector equality, the same jump also gives
the transition between successive upper frames. -/
theorem actualCyclicUpperFrame_eq_next_mul_jump (j : ℤ) {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) (lam : ℂ) :
    actualCyclicUpperFrame j x lam =
      actualCyclicUpperFrame (j + 1) x lam * actualCyclicStokesJump j x := by
  rw [actualCyclicUpperFrame_eq_lower_mul_jump j x lam]
  have h := actualCyclicUpperFrame_eq_previousLower (j + 1) hx
  rw [add_sub_cancel_right] at h
  rw [h]

end WP.Analysis.PainleveKapaevActual
