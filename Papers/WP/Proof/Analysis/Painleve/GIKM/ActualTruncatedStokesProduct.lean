import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualCyclicFrameMonodromy

/-! The original monodromy equation with one vanishing Stokes multiplier. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevActual

open Complex Matrix Set PainleveInfinityActual

/-- One zero Stokes multiplier leaves two fixed entries and a complementary upper pair. -/
theorem truncatedStokesProduct (a b c e : ℂ)
    (h : upperStokes a * lowerStokes b * upperStokes c * lowerStokes 0 * upperStokes e =
      I • sigma1) :
    a = I ∧ b = I ∧ c + e = I := by
  have hL : lowerStokes 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerStokes]
  have hU : upperStokes 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperStokes]
  have hAdd : upperStokes c * upperStokes e = upperStokes (c + e) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperStokes, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  rw [hL, mul_one, mul_assoc (upperStokes a * lowerStokes b), hAdd] at h
  apply degenerateStokesProduct a b (c + e)
  rwa [hL, hU, mul_one, mul_one]

/-- The same relation applies to five consecutive jumps of the actual entire spectral frames. -/
theorem actualCyclicStokesJump_truncated {j : ℤ} {x : ℂ}
    (hx : x ∈ actualKapaevRegularSet 0) {a b c e : ℂ}
    (h₁ : actualCyclicStokesJump (j - 1) x = upperStokes a)
    (h₂ : actualCyclicStokesJump (j - 2) x = lowerStokes b)
    (h₃ : actualCyclicStokesJump (j - 3) x = upperStokes c)
    (h₄ : actualCyclicStokesJump (j - 4) x = lowerStokes 0)
    (h₅ : actualCyclicStokesJump (j - 5) x = upperStokes e) :
    a = I ∧ b = I ∧ c + e = I := by
  have h := actualCyclicStokesJump_five_product j hx
  rw [h₁, h₂, h₃, h₄, h₅] at h
  exact truncatedStokesProduct a b c e h

end WP.Analysis.PainleveKapaevActual
