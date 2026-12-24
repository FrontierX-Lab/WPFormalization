import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Data.Matrix.Basic

/-! Evaluation of an original homogeneous equation after applying
a matrix to the coordinates of a linear system. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct
open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A C T : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing C] [Algebra R C] [CommRing T] [Algebra R T] {r s : ℕ}

private def image (X : Matrix (Fin s) (Fin r) C) (v : Fin s → A) (i : Fin r) :
    C ⊗[R] A := ∑ j, X j i ⊗ₜ[R] v j

/-- Substitute the linear combinations specified by the columns of the matrix. -/
def actualPowerMatrixRelation (X : Matrix (Fin s) (Fin r) C) (v : Fin s → A)
    (p : MvPolynomial (Fin r) R) : C ⊗[R] A :=
  aeval (image (R := R) X v) p

private theorem tensorMap (f : C →ₐ[R] T) (x : C ⊗[R] A) :
    TensorProduct.map f.toLinearMap LinearMap.id x =
      Algebra.TensorProduct.map f (AlgHom.id R A) x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The evaluated relation specializes entry by entry on the test matrix. -/
theorem actualPowerMatrixRelation_map (X : Matrix (Fin s) (Fin r) C) (v : Fin s → A)
    (p : MvPolynomial (Fin r) R) (f : C →ₐ[R] T) :
    TensorProduct.map f.toLinearMap LinearMap.id (actualPowerMatrixRelation X v p) =
      actualPowerMatrixRelation (X.map f) v p := by
  rw [tensorMap, actualPowerMatrixRelation, comp_aeval_apply, actualPowerMatrixRelation]
  have h : (fun i => Algebra.TensorProduct.map f (AlgHom.id R A) (image X v i)) =
      image (R := R) (X.map f) v := by
    funext i
    simp only [image, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Matrix.map_apply]
  rw [h]

variable (G : ℕ → Submodule R A) [GradedAlgebra G] (d : ℕ)

private abbrev W (C : Type) [CommRing C] [Algebra R C] (k : ℕ) :=
  ((G k).baseChange C).restrictScalars R

private theorem power_le (C : Type) [CommRing C] [Algebra R C] (n : ℕ) :
    (W G C d) ^ n ≤ W G C (n • d) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, Submodule.one_le]
    exact SetLike.one_mem_graded (fun i => (G i).baseChange C)
  | succ n ih =>
    rw [pow_succ, succ_nsmul, Submodule.mul_le]
    intro x hx y hy
    have hx' : x ∈ (G (n • d)).baseChange C := ih hx
    have hy' : y ∈ (G d).baseChange C := hy
    exact SetLike.mul_mem_graded hx' hy'

/-- A degree-n relation on degree-d sections evaluates in the actual
scalar extension of the degree-n·d piece, even for a nonflat test algebra. -/
theorem actualPowerMatrixRelation_mem (X : Matrix (Fin s) (Fin r) C)
    (v : Fin s → A) (hv : ∀ j, v j ∈ G d) {n : ℕ} (p : MvPolynomial (Fin r) R)
    (hp : p ∈ homogeneousSubmodule (Fin r) R n) :
    actualPowerMatrixRelation X v p ∈ (G (n • d)).baseChange C := by
  let a : MvPolynomial (Fin r) R →ₐ[R] C ⊗[R] A := aeval (image X v)
  have h : (homogeneousSubmodule (Fin r) R 1).map a.toLinearMap ≤ W G C d := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change a (MvPolynomial.X i) ∈ (G d).baseChange C
    rw [show a = aeval (image (R := R) X v) from rfl, aeval_X]
    exact Submodule.sum_mem _ (fun j _ => Submodule.tmul_mem_baseChange_of_mem _ (hv j))
  have hn : (homogeneousSubmodule (Fin r) R n).map a.toLinearMap ≤ W G C (n • d) := by
    rw [← homogeneousSubmodule_one_pow, Submodule.map_pow]
    exact (pow_le_pow_left' h n).trans (power_le G d C n)
  exact hn (Submodule.mem_map_of_mem hp)

end WP.AlgebraicGeometry.MarkedCurves
