import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevLax
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual polynomial Picard iterates for the SAME literal Kapaev spectral matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveSpectralActual
open Complex Set Filter Matrix Polynomial
open PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

abbrev Mat2Poly := Matrix (Fin 2) (Fin 2) (Polynomial ℂ)

/-- An explicit finite polynomial primitive, with no integration constant. -/
def zeroPrimitive (p : Polynomial ℂ) : Polynomial ℂ :=
  p.sum (fun n c => monomial (n + 1) (c / ((n + 1 : ℕ) : ℂ)))

lemma zeroPrimitive_derivative (p : Polynomial ℂ) : (zeroPrimitive p).derivative = p := by
  classical
  unfold zeroPrimitive
  simp only [Polynomial.sum, map_sum, derivative_monomial_succ]
  conv_rhs => rw [← Polynomial.sum_monomial_eq p]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  norm_num only [Nat.cast_add, Nat.cast_one]
  rw [div_mul_cancel₀ _ hn0]

lemma zeroPrimitive_eval_zero (p : Polynomial ℂ) : (zeroPrimitive p).eval 0 = 0 := by
  unfold zeroPrimitive
  rw [Polynomial.eval_sum]
  simp only [Polynomial.eval_monomial, pow_succ, mul_zero]
  simp only [Polynomial.sum, Finset.sum_const_zero]

/-- Entrywise evaluation keeps the actual two-by-two matrix object. -/
def polyMatEval (p : Mat2Poly) (lam : ℂ) : Mat2 := fun i j => (p i j).eval lam

def polyMatPrimitive (p : Mat2Poly) : Mat2Poly := fun i j => zeroPrimitive (p i j)

lemma polyMatEval_one (lam : ℂ) : polyMatEval 1 lam = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polyMatEval]

lemma polyMatEval_mul (p q : Mat2Poly) (lam : ℂ) :
    polyMatEval (p * q) lam = polyMatEval p lam * polyMatEval q lam := by
  ext i j
  simp [polyMatEval, Matrix.mul_apply]

lemma polyMatPrimitive_hasDerivAt (p : Mat2Poly) (lam : ℂ) :
    HasDerivAt (polyMatEval (polyMatPrimitive p)) (polyMatEval p lam) lam := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [polyMatPrimitive, polyMatEval, zeroPrimitive_derivative] using
    (zeroPrimitive (p i j)).hasDerivAt lam

lemma polyMatPrimitive_eval_zero (p : Mat2Poly) : polyMatEval (polyMatPrimitive p) 0 = 0 := by
  ext i j
  exact zeroPrimitive_eval_zero _

/-- The original actual A as a matrix of degree-two complex polynomials in the spectral variable. -/
def actualSpectralPolynomial (k : ℤ) (x : ℂ) : Mat2Poly :=
  !![C (-deriv (actualKapaevY k) x),
      C 2 * (Polynomial.X : Polynomial ℂ) ^ 2 +
        C (2 * actualKapaevY k x) * (Polynomial.X : Polynomial ℂ) +
        C (x + 2 * (actualKapaevY k x) ^ 2);
    C 2 * (Polynomial.X : Polynomial ℂ) - C (2 * actualKapaevY k x), C (deriv (actualKapaevY k) x)]

lemma actualSpectralPolynomial_eval (k : ℤ) (x lam : ℂ) :
    polyMatEval (actualSpectralPolynomial k x) lam = actualLaxA k lam x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [polyMatEval, actualSpectralPolynomial, actualLaxA] <;> ring

/-- ONE sequence of actual polynomial matrices, independent of any disc radius. -/
def picardPolynomial (k : ℤ) (x : ℂ) : ℕ → Mat2Poly :=
  Nat.rec 1 (fun _ p =>
    polyMatPrimitive (actualSpectralPolynomial k x * p))

def picardTerm (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) : Mat2 :=
  polyMatEval (picardPolynomial k x n) lam

lemma picardTerm_zero (k : ℤ) (x lam : ℂ) : picardTerm k x 0 lam = 1 :=
  polyMatEval_one lam

lemma picardTerm_succ_at_zero (k : ℤ) (x : ℂ) (n : ℕ) : picardTerm k x (n + 1) 0 = 0 :=
  polyMatPrimitive_eval_zero _

/-- The derivative is an actual proved matrix derivative, not a recurrence field assumed. -/
lemma picardTerm_succ_hasDerivAt (k : ℤ) (x : ℂ) (n : ℕ) (lam : ℂ) :
    HasDerivAt (picardTerm k x (n + 1)) (actualLaxA k lam x * picardTerm k x n lam) lam := by
  have hd := polyMatPrimitive_hasDerivAt
    (actualSpectralPolynomial k x * picardPolynomial k x n) lam
  rw [polyMatEval_mul, actualSpectralPolynomial_eval] at hd
  exact hd

lemma picardTerm_differentiable (k : ℤ) (x : ℂ) (n : ℕ) :
    Differentiable ℂ (picardTerm k x n) := by
  cases n with
  | zero =>
      have he : picardTerm k x 0 = (fun _ : ℂ => (1 : Mat2)) :=
        funext (fun lam => picardTerm_zero k x lam)
      rw [he]
      exact differentiable_const _
  | succ n => exact fun lam => (picardTerm_succ_hasDerivAt k x n lam).differentiableAt

end WP.Analysis.PainleveSpectralActual
