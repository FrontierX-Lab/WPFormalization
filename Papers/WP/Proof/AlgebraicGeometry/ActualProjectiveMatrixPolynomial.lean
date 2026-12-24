import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! The original linear changes of coordinates in actual homogeneous polynomial rings. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

/-- The actual homogeneous linear form in the selected row of the matrix. -/
def actualProjectiveMatrixLinearForm (M : Matrix ι ι R) (i : ι) : MvPolynomial ι R :=
  ∑ j, C (M i j) * X j

/-- The actual polynomial substitution on every original homogeneous coordinate. -/
def actualProjectiveMatrixSubstitution (M : Matrix ι ι R) :
    MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  aeval (actualProjectiveMatrixLinearForm M)

@[simp]
theorem actualProjectiveMatrixSubstitution_X (M : Matrix ι ι R) (i : ι) :
    actualProjectiveMatrixSubstitution M (X i) = actualProjectiveMatrixLinearForm M i :=
  aeval_X _ _

@[simp]
theorem actualProjectiveMatrixSubstitution_C (M : Matrix ι ι R) (r : R) :
    actualProjectiveMatrixSubstitution M (C r) = C r :=
  (actualProjectiveMatrixSubstitution M).commutes r

/-- The literal substitution composition is matrix multiplication in the
order induced by applying the first matrix to the input projective coordinates. -/
theorem actualProjectiveMatrixSubstitution_mul (M N : Matrix ι ι R) :
    (actualProjectiveMatrixSubstitution N).comp (actualProjectiveMatrixSubstitution M) =
      actualProjectiveMatrixSubstitution (M * N) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, actualProjectiveMatrixSubstitution_X,
    actualProjectiveMatrixLinearForm, map_sum, map_mul, actualProjectiveMatrixSubstitution_C,
    Finset.mul_sum]
  simp only [← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]

/-- The identity matrix gives the identity on the actual coordinate ring. -/
theorem actualProjectiveMatrixSubstitution_one [DecidableEq ι] :
    actualProjectiveMatrixSubstitution (1 : Matrix ι ι R) =
      AlgHom.id R (MvPolynomial ι R) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [actualProjectiveMatrixLinearForm, Matrix.one_apply, ite_mul]

/-- The same linear form works after any literal change of coefficients. -/
theorem actualProjectiveMatrixLinearForm_map (f : R →+* S) (M : Matrix ι ι R) (i : ι) :
    MvPolynomial.map f (actualProjectiveMatrixLinearForm M i) =
      actualProjectiveMatrixLinearForm (M.map f) i := by
  simp only [actualProjectiveMatrixLinearForm, map_sum, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X, Matrix.map_apply]

/-- The actual polynomial substitutions commute with arbitrary coefficient ring maps. -/
theorem actualProjectiveMatrixSubstitution_map (f : R →+* S) (M : Matrix ι ι R) :
    (MvPolynomial.map f).comp (actualProjectiveMatrixSubstitution M).toRingHom =
      (actualProjectiveMatrixSubstitution (M.map f)).toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.map f (actualProjectiveMatrixSubstitution M (C r)) =
      actualProjectiveMatrixSubstitution (M.map f) (MvPolynomial.map f (C r))
    rw [actualProjectiveMatrixSubstitution_C, MvPolynomial.map_C,
      actualProjectiveMatrixSubstitution_C]
  · intro i
    change MvPolynomial.map f (actualProjectiveMatrixSubstitution M (X i)) =
      actualProjectiveMatrixSubstitution (M.map f) (MvPolynomial.map f (X i))
    rw [actualProjectiveMatrixSubstitution_X, MvPolynomial.map_X,
      actualProjectiveMatrixSubstitution_X, actualProjectiveMatrixLinearForm_map]

/-- Every matrix row is homogeneous of the common weight of the coordinates. -/
theorem actualProjectiveMatrixLinearForm_mem (d : ℕ) (M : Matrix ι ι R) (i : ι) :
    actualProjectiveMatrixLinearForm M i ∈ weightedHomogeneousSubmodule R (fun _ => d) d := by
  unfold actualProjectiveMatrixLinearForm
  apply Submodule.sum_mem
  intro j _
  have hX : (X j : MvPolynomial ι R) ∈
      weightedHomogeneousSubmodule R (fun _ : ι => d) d :=
    isWeightedHomogeneous_X R (fun _ : ι => d) j
  have hC : M i j • (X j : MvPolynomial ι R) = C (M i j) * X j :=
    MvPolynomial.smul_eq_C_mul (X j) (M i j)
  exact hC ▸ Submodule.smul_mem _ (M i j) hX

end WP.AlgebraicGeometry.MarkedCurves
