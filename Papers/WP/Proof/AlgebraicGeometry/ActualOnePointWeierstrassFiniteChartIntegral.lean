import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartAlgebras
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Lean.Elab.Tactic.Omega

/-! The finite affine chart of every short Weierstrass cubic over a field is integral. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type*) [Field K] (A B : K)

private theorem shortCubicRightSide_degree : ((X : Polynomial K) ^ 3 + C A * X + C B).natDegree = 3 := by
  have h : (C A * (X : Polynomial K)).natDegree ≤ 1 := (natDegree_C_mul_le A X).trans_eq natDegree_X
  have hlt : (C A * (X : Polynomial K)).natDegree < ((X : Polynomial K) ^ 3).natDegree := by
    rw [natDegree_X_pow]
    exact h.trans_lt (by decide : 1 < 3)
  have h₁ : ((X : Polynomial K) ^ 3 + C A * X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hb : (C B).natDegree < ((X : Polynomial K) ^ 3 + C A * X).natDegree := by
    rw [natDegree_C, h₁]
    decide
  rw [natDegree_add_eq_left_of_natDegree_lt hb, h₁]

/-- The actual affine chart relation is irreducible, since its right side has odd degree. -/
theorem zChartPolynomial_irreducible : Irreducible (zChartPolynomial A B) := by
  have hd : (zChartPolynomial A B).natDegree = 2 := natDegree_X_pow_sub_C
  apply ((zChartPolynomial_monic A B).irreducible_iff_roots_eq_zero_of_degree_le_three
    hd.ge (hd.trans_le (by decide : 2 ≤ 3))).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro z hz
  have hRoot := (mem_roots (zChartPolynomial_monic A B).ne_zero).mp hz
  have hSquare : z ^ 2 = (X : Polynomial K) ^ 3 + C A * X + C B := by
    apply sub_eq_zero.mp
    simpa [zChartPolynomial, IsRoot] using hRoot
  have hDegree := congrArg natDegree hSquare
  rw [natDegree_pow, shortCubicRightSide_degree] at hDegree
  omega

/-- The original `Z = 1` chart algebra is a domain over any field. -/
theorem zChartAlgebra_isDomain : IsDomain (zChartAlgebra A B) :=
  AdjoinRoot.isDomain_of_prime (irreducible_iff_prime.mp (zChartPolynomial_irreducible K A B))

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
