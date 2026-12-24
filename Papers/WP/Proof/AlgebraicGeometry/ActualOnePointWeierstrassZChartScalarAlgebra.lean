import Mathlib.Tactic.FinCases
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAffineUnitWeights

/-! Literal coefficient changes on the original monic affine short cubic. -/

noncomputable section
set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (A B : R)

private abbrev coefficientPolynomialMap := Polynomial.mapRingHom g
private abbrev targetAlgebra := zChartAlgebra (g A) (g B)
private abbrev toTarget :=
  (AdjoinRoot.of (zChartPolynomial (g A) (g B))).comp (coefficientPolynomialMap g)

private theorem toTarget_relation :
    (zChartPolynomial A B).eval₂ (toTarget g A B) (zChartAlgebraY (g A) (g B)) = 0 := by
  have evaluated :
      ((X : Polynomial (Polynomial R)) ^ 2 - C ((X : R[X]) ^ 3 + C A * X + C B)).eval₂
        (toTarget g A B) (zChartAlgebraY (g A) (g B)) = 0 := by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    apply sub_eq_zero.mpr
    simpa only [toTarget, RingHom.comp_apply, coe_mapRingHom, AdjoinRoot.algebraMap_eq,
      zChartAlgebraY, map_add, map_mul, map_pow, Polynomial.map_X, Polynomial.map_C] using
      zChartPolynomial_relation (g A) (g B)
  exact evaluated

/-- The scalar map of the actual affine rings takes both original coordinates to themselves. -/
def zChartAlgebraScalarMap : zChartAlgebra A B →+* targetAlgebra g A B :=
  AdjoinRoot.lift (toTarget g A B) (zChartAlgebraY (g A) (g B)) (toTarget_relation g A B)

theorem zChartAlgebraScalarMap_polynomial (p : R[X]) :
    zChartAlgebraScalarMap g A B (algebraMap R[X] (zChartAlgebra A B) p) =
      algebraMap S[X] (targetAlgebra g A B) (p.map g) := by
  change AdjoinRoot.lift (toTarget g A B) _ (toTarget_relation g A B)
    (AdjoinRoot.of (zChartPolynomial A B) p) = toTarget g A B p
  exact AdjoinRoot.lift_of (toTarget_relation g A B)

theorem zChartAlgebraScalarMap_ground (a : R) :
    zChartAlgebraScalarMap g A B (algebraMap R (zChartAlgebra A B) a) =
      algebraMap S (targetAlgebra g A B) (g a) := by
  change zChartAlgebraScalarMap g A B (algebraMap R[X] (zChartAlgebra A B) (C a)) = _
  rw [zChartAlgebraScalarMap_polynomial, Polynomial.map_C]
  rfl

theorem zChartAlgebraScalarMap_x :
    zChartAlgebraScalarMap g A B (zChartAlgebraX A B) = zChartAlgebraX (g A) (g B) := by
  change zChartAlgebraScalarMap g A B (algebraMap R[X] (zChartAlgebra A B) X) = _
  rw [zChartAlgebraScalarMap_polynomial, Polynomial.map_X]
  rfl

theorem zChartAlgebraScalarMap_y :
    zChartAlgebraScalarMap g A B (zChartAlgebraY A B) = zChartAlgebraY (g A) (g B) :=
  AdjoinRoot.lift_root (toTarget_relation g A B)

/-- A single monic-basis term in the original affine algebra. -/
def zChartAlgebraBasisTerm (i : Fin 2) (n : ℕ) (a : R) : zChartAlgebra A B :=
  algebraMap R[X] (zChartAlgebra A B) (C a * X ^ n) * zChartAlgebraY A B ^ (i : ℕ)

theorem zChartAlgebraScalarMap_basisTerm (i : Fin 2) (n : ℕ) (a : R) :
    zChartAlgebraScalarMap g A B (zChartAlgebraBasisTerm A B i n a) =
      zChartAlgebraBasisTerm (g A) (g B) i n (g a) := by
  simp only [zChartAlgebraBasisTerm, map_mul, map_pow, zChartAlgebraScalarMap_polynomial,
    zChartAlgebraScalarMap_y, Polynomial.map_C, Polynomial.map_X]

section Basis

variable [Nontrivial R] [Nontrivial S]

private theorem basis_eq_power (i : Fin 2) :
    zChartAlgebra_basis A B i = zChartAlgebraY A B ^ (i : ℕ) := by
  rw [zChartAlgebra_basis, Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (zChartPolynomial_monic A B)).basis_eq_pow _

theorem zChartAlgebraBasisTerm_repr (i j : Fin 2) (n : ℕ) (a : R) :
    (zChartAlgebra_basis A B).repr (zChartAlgebraBasisTerm A B i n a) j =
      if i = j then C a * X ^ n else 0 := by
  let b := zChartAlgebra_basis A B
  change b.repr (zChartAlgebraBasisTerm A B i n a) j = _
  have hPower : b i = zChartAlgebraY A B ^ (i : ℕ) := basis_eq_power A B i
  have hTerm : zChartAlgebraBasisTerm A B i n a = (C a * X ^ n) • b i := by
    rw [zChartAlgebraBasisTerm, Algebra.smul_def, hPower]
  rw [hTerm, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
  by_cases h : i = j <;> simp [h, smul_eq_mul]

theorem zChartAlgebraBasisTerm_coeff (i j : Fin 2) (n m : ℕ) (a : R) :
    ((zChartAlgebra_basis A B).repr (zChartAlgebraBasisTerm A B i n a) j).coeff m =
      if i = j ∧ n = m then a else 0 := by
  by_cases h : i = j
  · simp [zChartAlgebraBasisTerm_repr, h, eq_comm]
  · simp [zChartAlgebraBasisTerm_repr, h]

/-- The two polynomial coefficient readouts of the actual monic chart commute
with arbitrary changes between nontrivial coefficient rings. -/
theorem zChartAlgebraScalarMap_repr (v : zChartAlgebra A B) (i : Fin 2) :
    (zChartAlgebra_basis (g A) (g B)).repr (zChartAlgebraScalarMap g A B v) i =
      ((zChartAlgebra_basis A B).repr v i).map g := by
  let b := zChartAlgebra_basis A B
  let c := zChartAlgebra_basis (g A) (g B)
  let f := zChartAlgebraScalarMap g A B
  have h (j : Fin 2) :
      f (b.repr v j • b j) = ((b.repr v j).map g) • c j := by
    simp only [Algebra.smul_def, b, c, f, basis_eq_power, map_mul, map_pow,
      zChartAlgebraScalarMap_polynomial, zChartAlgebraScalarMap_y]
  have hExp : f v = ∑ j : Fin 2, ((b.repr v j).map g) • c j := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    exact Finset.sum_congr rfl (fun j _ => h j)
  change c.repr (f v) i = (b.repr v i).map g
  rw [hExp]
  fin_cases i <;> simp [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul]

end Basis

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
