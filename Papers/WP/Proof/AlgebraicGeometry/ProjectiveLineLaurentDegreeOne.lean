import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting
import Mathlib.Algebra.Polynomial.Inductions

/-! The literal Laurent matching and difference operators for the
degree-one positive line on the two actual projective-line charts. -/

noncomputable section
set_option autoImplicit false

open Polynomial LaurentPolynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {R : Type*} [CommRing R]

private theorem cancel_laurent_coordinate (p : R[X]) :
    T 1 * LaurentPolynomial.invert ((X * p).toLaurent) =
      LaurentPolynomial.invert p.toLaurent := by
  rw [map_mul, toLaurent_X, map_mul, invert_T, ← mul_assoc, ← T_add,
    show (1 : ℤ) + -1 = 0 from by decide, T_zero, one_mul]

/-- The degree-one matching operator only retains the constant and first
polynomial coefficients, over every coefficient ring. -/
theorem laurentDegreeOneMatching (p q : R[X])
    (h : q.toLaurent = T 1 * LaurentPolynomial.invert p.toLaurent) :
    ∃! ab : R × R, p = Polynomial.C ab.1 + Polynomial.C ab.2 * X ∧
      q = Polynomial.C ab.2 + Polynomial.C ab.1 * X := by
  let a := p.coeff 0
  have hp : p = X * p.divX + Polynomial.C a := (X_mul_divX_add p).symm
  have hsplit : q.toLaurent =
      LaurentPolynomial.invert p.divX.toLaurent + (Polynomial.C a * X).toLaurent := by
    rw [h]
    nth_rw 1 [hp]
    rw [map_add,map_add,mul_add,cancel_laurent_coordinate, map_mul,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X, invert_C, mul_comm]
  have hcons : LaurentPolynomial.invert p.divX.toLaurent =
    (q - Polynomial.C a * X).toLaurent := by
    rw [map_sub, hsplit, add_sub_cancel_right]
  obtain ⟨b,⟨hDiv,hQ⟩,_⟩ := WP.Geometry.LaurentMatching.existsUnique_constants
    p.divX (q - Polynomial.C a * X) hcons
  refine ⟨(a,b),⟨?_,?_⟩,?_⟩
  · rw [hp,hDiv]
    ring
  · rw [← hQ, sub_add_cancel]
  · intro cd hcd
    have hpa := congrArg (fun p : R[X] => p.coeff 0) hcd.1
    have hq' : q = Polynomial.C b + Polynomial.C a * X := by rw [← hQ,sub_add_cancel]
    have hqb := congrArg (fun p : R[X] => p.coeff 0) (hcd.2.symm.trans hq')
    apply Prod.ext
    · simpa [a] using hpa.symm
    · simpa using hqb

/-- On the genuine Laurent overlap the degree-one Čech difference
remains surjective, including after every coefficient extension. -/
theorem exists_laurentDegreeOneDifference (z : R[T;T⁻¹]) :
    ∃ p q : R[X], q.toLaurent - T 1 * LaurentPolynomial.invert p.toLaurent = z := by
  obtain ⟨a,b,h⟩ := exists_laurent_difference z
  exact ⟨X * a,b,(congrArg (b.toLaurent - ·) (cancel_laurent_coordinate a)).trans h⟩

end WP.AlgebraicGeometry.ProjectiveH1
