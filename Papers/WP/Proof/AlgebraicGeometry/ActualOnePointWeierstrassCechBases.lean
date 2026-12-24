import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCechOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassCechLaurentWeights
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

/-! The actual polynomial and Laurent monomial bases of the two chart algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Module
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

private theorem monicShortCubic_degree {S : Type*} [CommRing S] [Nontrivial S] (d e : S) :
    ((Polynomial.X : Polynomial S) ^ 3 +
      (Polynomial.C d * Polynomial.X + Polynomial.C e)).natDegree = 3 := by
  have h₁ : (Polynomial.C d * (Polynomial.X : Polynomial S)).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have h₂ : (Polynomial.C e).natDegree ≤ 1 := by simp only [Polynomial.natDegree_C, Nat.zero_le]
  have h := Polynomial.natDegree_add_le_of_degree_le h₁ h₂
  have hlt : (Polynomial.C d * (Polynomial.X : Polynomial S) + Polynomial.C e).natDegree <
      ((Polynomial.X : Polynomial S) ^ 3).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact h.trans_lt (by decide)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private def cubicPowerBasis {S : Type*} [CommRing S] (g : Polynomial S)
    (hm : g.Monic) (hd : g.natDegree = 3) : Basis (Fin 3) S (AdjoinRoot g) :=
  (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)

private theorem cubicPowerBasis_apply {S : Type*} [CommRing S] (g : Polynomial S)
    (hm : g.Monic) (hd : g.natDegree = 3) (i : Fin 3) :
    cubicPowerBasis g hm hd i = (AdjoinRoot.root g) ^ i.val := by
  rw [cubicPowerBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

variable (R : Type*) [CommRing R] [Nontrivial R] (A B : R)

private theorem affineOverY_degree : (affineOverYPolynomial R A B).natDegree = 3 :=
  monicShortCubic_degree _ _

private theorem markedY_degree : (yChartPolynomial A B).natDegree = 3 :=
  monicShortCubic_degree _ _

private theorem overlapLaurent_degree : (overlapLaurentPolynomial R A B).natDegree = 3 :=
  ((affineOverYPolynomial_monic R A B).natDegree_map
    (algebraMap (Polynomial R) (LaurentPolynomial R))).trans
    (affineOverY_degree R A B)

omit [Nontrivial R] in
private theorem overlapLaurent_monic : (overlapLaurentPolynomial R A B).Monic :=
  (affineOverYPolynomial_monic R A B).map _

/-- The actual finite chart basis is `Y^j X^i` with `0 ≤ i ≤ 2`. -/
def affineOverYMonomialBasis : Basis (Fin 3 × ℕ) R (AffineOverYRing R A B) :=
  (Polynomial.basisMonomials R).smulTower'
    (cubicPowerBasis _ (affineOverYPolynomial_monic R A B) (affineOverY_degree R A B))

/-- In the actual marked chart the basis is `(Z/Y)^j (X/Y)^i` with `0 ≤ i ≤ 2`. -/
def markedMonomialBasis : Basis (Fin 3 × ℕ) R (yChartAlgebra A B) :=
  (Polynomial.basisMonomials R).smulTower'
    (cubicPowerBasis _ (yChartPolynomial_monic A B) (markedY_degree R A B))

/-- The actual overlap Laurent basis allows all integral exponents of `Y`. -/
def overlapLaurentMonomialBasis : Basis CechLaurentIndex R (OverlapLaurentRing R A B) :=
  (AddMonoidAlgebra.basis ℤ R).smulTower'
    (cubicPowerBasis _ (overlapLaurent_monic R A B) (overlapLaurent_degree R A B))

theorem affineOverYMonomialBasis_apply (i : Fin 3) (j : ℕ) :
    affineOverYMonomialBasis R A B (i, j) =
      (AdjoinRoot.of (affineOverYPolynomial R A B) (Polynomial.X : Polynomial R)) ^ j *
        (AdjoinRoot.root (affineOverYPolynomial R A B)) ^ i.val := by
  simp only [affineOverYMonomialBasis, Basis.smulTower'_apply, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow, cubicPowerBasis_apply, Algebra.smul_def, map_pow]
  rfl

theorem markedMonomialBasis_apply (i : Fin 3) (j : ℕ) :
    markedMonomialBasis R A B (i, j) =
      (AdjoinRoot.of (yChartPolynomial A B) (Polynomial.X : Polynomial R)) ^ j *
        (AdjoinRoot.root (yChartPolynomial A B)) ^ i.val := by
  simp only [markedMonomialBasis, Basis.smulTower'_apply, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow, cubicPowerBasis_apply, Algebra.smul_def, map_pow]
  rfl

theorem overlapLaurentMonomialBasis_apply (i : Fin 3) (j : ℤ) :
    overlapLaurentMonomialBasis R A B (i, j) =
      algebraMap (LaurentPolynomial R) (OverlapLaurentRing R A B) (LaurentPolynomial.T j) *
        (AdjoinRoot.root (overlapLaurentPolynomial R A B)) ^ i.val := by
  simp only [overlapLaurentMonomialBasis, Basis.smulTower'_apply, AddMonoidAlgebra.basis_apply,
    cubicPowerBasis_apply, Algebra.smul_def]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
