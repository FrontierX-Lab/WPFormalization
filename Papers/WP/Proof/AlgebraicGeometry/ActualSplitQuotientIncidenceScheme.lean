import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The multiplication incidence between two split quotient charts is a closed affine scheme. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {a b c d : ℕ}

private abbrev Variables (a b c d : ℕ) := (Fin a × Fin b) ⊕ (Fin c × Fin d)

private abbrev P (R : Type) [CommRing R] (a b c d : ℕ) := MvPolynomial (Variables a b c d) R

private def blockX : Matrix (Fin a) (Fin b) (P R a b c d) :=
  fun i j => MvPolynomial.X (Sum.inl (i, j))

private def blockY : Matrix (Fin c) (Fin d) (P R a b c d) :=
  fun i j => MvPolynomial.X (Sum.inr (i, j))

private def coefficients {m n : Type} (A : Matrix m n R) : Matrix m n (P R a b c d) :=
  fun i j => MvPolynomial.C (A i j)

private def equation (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    Matrix (Fin c) (Fin b) (P R a b c d) :=
  coefficients B + blockY * coefficients D - (coefficients A + blockY * coefficients C) * blockX

private abbrev incidenceIdeal (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :=
  Ideal.span (Set.range (fun ij : Fin c × Fin b => equation A B C D ij.1 ij.2))

/-- Coefficients of the two quotient matrices subject to one fixed multiplication incidence. -/
abbrev actualSplitQuotientIncidenceRing (A : Matrix (Fin c) (Fin a) R)
    (B : Matrix (Fin c) (Fin b) R) (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :=
  P R a b c d ⧸ incidenceIdeal A B C D

private abbrev specialize {m n : Type} (A : Matrix m n R) : Matrix m n S :=
  fun i j => algebraMap R S (A i j)

private abbrev readX (f : P R a b c d →ₐ[R] S) : Matrix (Fin a) (Fin b) S :=
  fun i j => f (blockX i j)

private abbrev readY (f : P R a b c d →ₐ[R] S) : Matrix (Fin c) (Fin d) S :=
  fun i j => f (blockY i j)

private theorem equation_apply (f : P R a b c d →ₐ[R] S)
    (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) (i : Fin c) (j : Fin b) :
    f (equation A B C D i j) =
      (specialize B + readY f * specialize D - (specialize A + readY f * specialize C) *
        readX f : Matrix (Fin c) (Fin b) S) i j := by
  have hC (z : R) : f (MvPolynomial.C z) = algebraMap R S z := f.commutes z
  simp only [equation, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_add,
    map_sum, map_mul, coefficients, hC]

private abbrev Compatible (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R)
    (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin c) (Fin d) S) : Prop :=
  specialize B + Y * specialize D = (specialize A + Y * specialize C) * X

private def supplied (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin c) (Fin d) S) :
    P R a b c d →ₐ[R] S :=
  MvPolynomial.aeval (Sum.elim (fun ij => X ij.1 ij.2) (fun ij => Y ij.1 ij.2))

@[simp] private theorem readX_supplied (X : Matrix (Fin a) (Fin b) S)
    (Y : Matrix (Fin c) (Fin d) S) : readX (supplied (R := R) X Y) = X := by
  funext i j
  exact MvPolynomial.aeval_X _ _

@[simp] private theorem readY_supplied (X : Matrix (Fin a) (Fin b) S)
    (Y : Matrix (Fin c) (Fin d) S) : readY (supplied (R := R) X Y) = Y := by
  funext i j
  exact MvPolynomial.aeval_X _ _

private def compatibleHom (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R)
    (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin c) (Fin d) S) (h : Compatible A B C D X Y) :
    actualSplitQuotientIncidenceRing A B C D →ₐ[R] S := by
  let f := supplied (R := R) X Y
  have hKernel : incidenceIdeal A B C D ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change f (equation A B C D i j) = 0
    rw [equation_apply]
    simp only [f, readX_supplied, readY_supplied, h, sub_self, Matrix.zero_apply]
  exact Ideal.Quotient.liftₐ _ f (fun q hq => hKernel hq)

private def chartAlgebraPoints (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    (actualSplitQuotientIncidenceRing A B C D →ₐ[R] S) ≃
      {xy : Matrix (Fin a) (Fin b) S × Matrix (Fin c) (Fin d) S //
        Compatible A B C D xy.1 xy.2} where
  toFun f := by
    let g := f.comp (Ideal.Quotient.mkₐ R (incidenceIdeal A B C D))
    refine ⟨(readX g, readY g), Matrix.ext fun i j => sub_eq_zero.mp ?_⟩
    have he : Ideal.Quotient.mk (incidenceIdeal A B C D) (equation A B C D i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, j), rfl⟩)
    rw [← Matrix.sub_apply, ← equation_apply g]
    change f (Ideal.Quotient.mk (incidenceIdeal A B C D) (equation A B C D i j)) = 0
    rw [he, map_zero]
  invFun xy := compatibleHom A B C D xy.1.1 xy.1.2 xy.2
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  right_inv xy := by
    apply Subtype.ext
    let f := compatibleHom A B C D xy.val.1 xy.val.2 xy.property
    let q := Ideal.Quotient.mkₐ R (incidenceIdeal A B C D)
    have hf : f.comp q = supplied (R := R) xy.val.1 xy.val.2 :=
      Ideal.Quotient.liftₐ_comp _ _ _
    change (readX (f.comp q), readY (f.comp q)) = xy.val
    rw [hf, readX_supplied, readY_supplied]

/-- The actual closed incidence scheme represents pairs of box coordinates obeying the
matrix multiplication equation over every affine test algebra. -/
def actualSplitQuotientIncidencePoints (A : Matrix (Fin c) (Fin a) R)
    (B : Matrix (Fin c) (Fin b) R) (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    {f : Spec (CommRingCat.of S) ⟶
        Spec (CommRingCat.of (actualSplitQuotientIncidenceRing A B C D)) //
      f ≫ Spec.algebraMap R (actualSplitQuotientIncidenceRing A B C D) = Spec.algebraMap R S} ≃
      {xy : Matrix (Fin a) (Fin b) S × Matrix (Fin c) (Fin d) S //
        Compatible A B C D xy.1 xy.2} :=
  Spec.homEquivAlgHom.trans (chartAlgebraPoints A B C D)

end WP.AlgebraicGeometry
