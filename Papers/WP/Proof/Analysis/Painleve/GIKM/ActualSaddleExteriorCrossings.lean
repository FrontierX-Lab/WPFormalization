import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour
import Mathlib.Algebra.Polynomial.Roots

/-! The original saddle meets the full exterior supporting lines at finitely many points. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Polynomial Set

private def crossingPolynomial : ℝ[X] :=
  let T : ℝ[X] := Polynomial.X
  (Polynomial.C 3 - Polynomial.C 4 * T ^ 2) ^ 2 *
    (1 + Polynomial.C (8 / 3) * T ^ 2 + Polynomial.C (16 / 5) * T ^ 4) -
    (Polynomial.C (16 / 5) * T ^ 4 - Polynomial.C 3) ^ 2

private theorem crossingPolynomial_ne_zero : crossingPolynomial ≠ 0 := by
  intro h
  have h1 := congrArg (Polynomial.eval (1 : ℝ)) h
  norm_num [crossingPolynomial] at h1

/-- Only finitely many actual saddle parameters lie on an exterior supporting line. -/
theorem finite_saddle_supportingLine_parameters {a : ℝ} (ha : 0 < a) :
    {q : ℝ | Real.sqrt 3 * ((saddleContour a q).re + 2 * a) + (saddleContour a q).im = 0 ∨
      Real.sqrt 3 * ((saddleContour a q).re + 2 * a) - (saddleContour a q).im = 0}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot crossingPolynomial_ne_zero).subset ?_
  intro q hq
  let p := saddleP q
  let d := saddleD q
  let u := Real.sqrt 3 * ((saddleContour a q).re + 2 * a)
  let v := (saddleContour a q).im
  change u + v = 0 ∨ u - v = 0 at hq
  have hUV : u ^ 2 = v ^ 2 := by
    rcases hq with hh | hh
    · rw [show u = -v by linarith only [hh]]
      ring
    · rw [show u = v by linarith only [hh]]
  have hU : u = (3 * a / 2) * (Real.sqrt 3 * (1 + d)) := by
    dsimp only [u, d]
    rw [saddleContour_re]
    ring
  have hV : v = (3 * a / 2) * (-4 * p * q) := by
    dsimp only [v, p]
    rw [saddleContour_im]
    ring
  rw [hU, hV, (mul_pow (3 * a / 2) (Real.sqrt 3 * (1 + d)) 2),
    (mul_pow (3 * a / 2) (-4 * p * q) 2)] at hUV
  have hA : (3 * a / 2) ^ 2 ≠ 0 := by positivity
  have hScaled := mul_left_cancel₀ hA hUV
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hScaled
  have hP : p ^ 2 = q ^ 2 + 1 / 2 + d / 2 := saddleP_sq q
  have hD : d ^ 2 = 1 + (8 / 3 : ℝ) * q ^ 2 + (16 / 5 : ℝ) * q ^ 4 := saddleD_sq q
  have hLine : (3 - 4 * q ^ 2) * d = (16 / 5 : ℝ) * q ^ 4 - 3 := by
    linear_combination hScaled / 2 + 8 * q ^ 2 * hP - (3 / 2 : ℝ) * hD
  have hSquare := congrArg (· ^ 2) hLine
  rw [mul_pow, hD] at hSquare
  change IsRoot crossingPolynomial q
  simp only [IsRoot, crossingPolynomial, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_add,
    eval_one]
  exact sub_eq_zero.mpr hSquare

end WP.Analysis.PainleveKapaevSaddleActual
