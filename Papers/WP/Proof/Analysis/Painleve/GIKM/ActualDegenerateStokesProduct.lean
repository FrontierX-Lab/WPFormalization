import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityBranchGauge

/-! The finite monodromy calculation for the two vanishing Stokes
multipliers in Kapaev's normalization. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix
open PainleveInfinityActual

def upperStokes (s : ℂ) : Mat2 := !![1, s; 0, 1]
def lowerStokes (s : ℂ) : Mat2 := !![1, 0; s, 1]

private theorem upperStokes_zero : upperStokes 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperStokes]

private theorem lowerStokes_zero : lowerStokes 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes]

/-- The original five-factor monodromy product fixes the three remaining
multipliers when the final adjacent pair vanishes. -/
theorem degenerateStokesProduct (a b c : ℂ)
    (h : upperStokes a * lowerStokes b * upperStokes c * lowerStokes 0 * upperStokes 0 =
      I • sigma1) : a = I ∧ b = I ∧ c = I := by
  rw [lowerStokes_zero, upperStokes_zero, mul_one, mul_one] at h
  have hb : b = I := by
    simpa [upperStokes, lowerStokes, sigma1, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 1 0) h
  have hab : 1 + a * b = 0 := by
    simpa [upperStokes, lowerStokes, sigma1, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 0 0) h
  have hbc : b * c + 1 = 0 := by
    simpa [upperStokes, lowerStokes, sigma1, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two] using congrArg (fun M : Mat2 => M 1 1) h
  subst b
  refine ⟨?_, rfl, ?_⟩
  · apply mul_right_cancel₀ I_ne_zero
    rw [I_mul_I]
    linear_combination hab
  · apply mul_left_cancel₀ I_ne_zero
    rw [I_mul_I]
    linear_combination hbc

end WP.Analysis.PainleveKapaevActual
