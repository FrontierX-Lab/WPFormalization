import Papers.WP.Proof.AlgebraicGeometry.ActualGrassmannianSplitChart
import Papers.WP.Proof.AlgebraicGeometry.ActualMatrixSplitQuotientIncidence
import Papers.WP.Proof.AlgebraicGeometry.ActualSplitQuotientIncidenceScheme

/-! The incidence scheme classifies the actual quotient kernels in the two chosen charts. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {a b c d : ℕ}

private abbrev kernelChart (S : Type) [CommRing S] (m n : ℕ) :=
  {N : Submodule S ((Fin m → S) × (Fin n → S)) // actualGrassmannianSplitCondition N}

private def quotientCoordinate (m n : ℕ) :
    Matrix (Fin m) (Fin n) S ≃ kernelChart S m n :=
  Matrix.toLin'.toEquiv.trans actualGrassmannianSplitSubmodules

private abbrev block {m n : ℕ} (X : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) S :=
  fun i j => algebraMap R S (X i j)

/-- Linear map on the original two blocks after specializing the multiplication matrices. -/
def actualIncidenceBlockMap (A : Matrix (Fin c) (Fin a) R) (B : Matrix (Fin c) (Fin b) R)
    (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    ((Fin a → S) × (Fin b → S)) →ₗ[S] ((Fin c → S) × (Fin d → S)) :=
  (Matrix.toLin' (block A) ∘ₗ LinearMap.fst S _ _ +
    Matrix.toLin' (block B) ∘ₗ LinearMap.snd S _ _).prod
    (Matrix.toLin' (block C) ∘ₗ LinearMap.fst S _ _ +
      Matrix.toLin' (block D) ∘ₗ LinearMap.snd S _ _)

/-- Over every affine test algebra, the same closed incidence scheme represents precisely
the pairs of split kernels for which multiplication descends to the quotients. -/
def actualGrassmannianKernelIncidencePoints (A : Matrix (Fin c) (Fin a) R)
    (B : Matrix (Fin c) (Fin b) R) (C : Matrix (Fin d) (Fin a) R) (D : Matrix (Fin d) (Fin b) R) :
    {f : Spec (CommRingCat.of S) ⟶
        Spec (CommRingCat.of (actualSplitQuotientIncidenceRing A B C D)) //
      f ≫ Spec.algebraMap R (actualSplitQuotientIncidenceRing A B C D) = Spec.algebraMap R S} ≃
      {NN : kernelChart S a b × kernelChart S c d //
        Submodule.map (actualIncidenceBlockMap A B C D) NN.1.val ≤ NN.2.val} := by
  refine (actualSplitQuotientIncidencePoints A B C D).trans ?_
  refine Equiv.subtypeEquiv
    (Equiv.prodCongr (quotientCoordinate a b) (quotientCoordinate c d)) ?_
  rintro ⟨X, Y⟩
  exact (actualMatrixSplitQuotient_incidence
    (block A) (block B) (block C) (block D) X Y).symm

end WP.AlgebraicGeometry
