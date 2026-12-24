import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! Finite free affine algebras of the two dehomogenized short cubic equations. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R] (A B : R)

/-- On `Z = 1`, the equation is monic in `Y`, with `X` a base variable. -/
def zChartPolynomial : Polynomial (Polynomial R) :=
  X ^ 2 - C ((X : Polynomial R) ^ 3 + C A * X + C B)

/-- On `Y = 1`, the equation is monic in `X`, with `Z` a base variable. -/
def yChartPolynomial : Polynomial (Polynomial R) :=
  X ^ 3 + (C (C A * (X : Polynomial R) ^ 2) * X + C (C B * (X : Polynomial R) ^ 3 - X))

abbrev zChartAlgebra := AdjoinRoot (zChartPolynomial A B)
abbrev yChartAlgebra := AdjoinRoot (yChartPolynomial A B)

theorem zChartPolynomial_monic : (zChartPolynomial A B).Monic :=
  monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0)

theorem yChartPolynomial_monic : (yChartPolynomial A B).Monic := by
  apply monic_X_pow_add
  have ha := degree_C_mul_X_le (C A * (X : Polynomial R) ^ 2)
  have hb := degree_C_le (a := C B * (X : Polynomial R) ^ 3 - X)
  exact (degree_add_le _ _).trans_lt (max_lt (ha.trans_lt (by norm_num)) (hb.trans_lt (by norm_num)))

theorem zChartPolynomial_relation :
    (AdjoinRoot.root (zChartPolynomial A B)) ^ 2 =
      algebraMap (Polynomial R) (zChartAlgebra A B) ((X : Polynomial R) ^ 3 + C A * X + C B) := by
  apply sub_eq_zero.mp
  have h : (X ^ 2 - C ((X : Polynomial R) ^ 3 + C A * X + C B)).eval₂
      (algebraMap (Polynomial R) (zChartAlgebra A B)) (AdjoinRoot.root (zChartPolynomial A B)) = 0 :=
    AdjoinRoot.eval₂_root (zChartPolynomial A B)
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using h

theorem yChartPolynomial_relation :
    (AdjoinRoot.root (yChartPolynomial A B)) ^ 3 +
        (algebraMap (Polynomial R) (yChartAlgebra A B) (C A * X ^ 2) *
          AdjoinRoot.root (yChartPolynomial A B) +
        algebraMap (Polynomial R) (yChartAlgebra A B) (C B * X ^ 3 - X)) = 0 := by
  have h : (X ^ 3 + (C (C A * (X : Polynomial R) ^ 2) * X + C (C B * (X : Polynomial R) ^ 3 - X))).eval₂
      (algebraMap (Polynomial R) (yChartAlgebra A B)) (AdjoinRoot.root (yChartPolynomial A B)) = 0 :=
    AdjoinRoot.eval₂_root (yChartPolynomial A B)
  simpa only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, add_assoc] using h

variable [Nontrivial R]

/-- The `Z = 1` chart algebra is free of rank two over its `X` polynomial ring. -/
def zChartAlgebra_basis : Module.Basis (Fin 2) (Polynomial R) (zChartAlgebra A B) :=
  (AdjoinRoot.powerBasisAux' (zChartPolynomial_monic A B)).reindex (finCongr natDegree_X_pow_sub_C)

/-- The `Y = 1` chart algebra is free of rank three over its `Z` polynomial ring. -/
def yChartAlgebra_basis : Module.Basis (Fin 3) (Polynomial R) (yChartAlgebra A B) := by
  have h : (yChartPolynomial A B).natDegree ≤ 3 ∧ (yChartPolynomial A B).coeff 3 = 1 := by
    constructor
    · have h₁ : (C (C A * (X : Polynomial R) ^ 2) * (X : Polynomial (Polynomial R))).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      have h₂ : (C (C B * (X : Polynomial R) ^ 3 - X)).natDegree ≤ 1 := by
        rw [natDegree_C]
        exact Nat.zero_le _
      have h₃ := natDegree_add_le_of_degree_le h₁ h₂
      exact natDegree_add_le_of_degree_le (natDegree_X_pow_le 3) (h₃.trans (by decide))
    · simp only [yChartPolynomial, coeff_add, coeff_X_pow_self, coeff_C_mul_X, coeff_C,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, ite_false, add_zero]
  have hg := (isMonicOfDegree_iff _ _).mpr h
  exact (AdjoinRoot.powerBasisAux' (yChartPolynomial_monic A B)).reindex (finCongr hg.natDegree_eq)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
