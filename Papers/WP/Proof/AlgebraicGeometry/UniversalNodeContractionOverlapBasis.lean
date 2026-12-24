import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionBasis
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionIncidence
import Mathlib.Algebra.MonoidAlgebra.Module

/-! The normal form of the original contraction and of its Laurent overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Polynomial WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

/-- Scaling of an original basis element in the first chart. -/
def contractionLeftScale (d : ℤ) : B :=
  match d with
  | .ofNat n => u ^ n
  | .negSucc _ => 1

/-- Scaling of an original basis element in the second chart. -/
def contractionRightScale (d : ℤ) : B :=
  match d with
  | .ofNat _ => 1
  | .negSucc n => v ^ (n + 1)

/-- The original first restriction is diagonal in the actual nodal bases. -/
theorem contractionLeft_basis (d : ℤ) :
    contractLeft u v (NodeLaurent.nodeBasis B (u * v) d) =
      contractionLeftScale u d • NodeLaurent.nodeBasis B v d := by
  cases d with
  | ofNat n => exact (contractLeft_nodeBasis u v n).1
  | negSucc n =>
    have hd : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    simpa only [hd, contractionLeftScale, one_smul] using (contractLeft_nodeBasis u v (n + 1)).2

/-- The original second restriction is diagonal in the actual nodal bases. -/
theorem contractionRight_basis (d : ℤ) :
    contractRight u v (NodeLaurent.nodeBasis B (u * v) d) =
      contractionRightScale v d • NodeLaurent.nodeBasis B u d := by
  cases d with
  | ofNat n =>
    rw [contractionRightScale, one_smul]
    exact (contractRight_nodeBasis u v n).1
  | negSucc n =>
    have hd : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    exact hd ▸ (contractRight_nodeBasis u v (n + 1)).2

/-- The original first overlap restriction is diagonal in the actual Laurent basis. -/
theorem contractionLeftOverlap_basis (d : ℤ) :
    leftOverlap v (NodeLaurent.nodeBasis B v d) =
      contractionRightScale v d • (AddMonoidAlgebra.basis ℤ B d : LaurentPolynomial B) := by
  cases d with
  | ofNat n =>
    rw [contractionRightScale, one_smul]
    change NodeLaurent.coordinateMap B v false (NodeLaurent.nodeBasis B v (n : ℤ)) =
      (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial B)
    rw [NodeLaurent.coordinateMap_basis_nat]
    simp [NodeLaurent.xValue, LaurentPolynomial.T_pow]
  | negSucc n =>
    have hd : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    change NodeLaurent.coordinateMap B v false (NodeLaurent.nodeBasis B v (Int.negSucc n)) =
      v ^ (n + 1) • (LaurentPolynomial.T (Int.negSucc n) : LaurentPolynomial B)
    rw [hd, NodeLaurent.coordinateMap_basis_neg_nat]
    simp [NodeLaurent.yValue, mul_pow, LaurentPolynomial.T_pow, Algebra.smul_def]

private theorem rightOverlap_x (a : B) :
    rightOverlap a (branchCoordinate a false) = LaurentPolynomial.C a * LaurentPolynomial.T 1 :=
  Polynomial.aevalAeval_X _ _

private theorem rightOverlap_y (a : B) :
    rightOverlap a (branchCoordinate a true) = LaurentPolynomial.T (-1) :=
  Polynomial.aevalAeval_Y _ _

/-- The original second overlap restriction is diagonal in the same Laurent basis. -/
theorem contractionRightOverlap_basis (d : ℤ) :
    rightOverlap u (NodeLaurent.nodeBasis B u d) =
      contractionLeftScale u d • (AddMonoidAlgebra.basis ℤ B d : LaurentPolynomial B) := by
  cases d with
  | ofNat n =>
    change rightOverlap u (NodeLaurent.nodeBasis B u (n : ℤ)) =
      u ^ n • (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial B)
    have h : NodeLaurent.nodeBasis B u (n : ℤ) = branchCoordinate u false ^ n := by
      rw [NodeLaurent.nodeBasis_apply, NodeLaurent.axisMonomial_nat, map_pow]
      rfl
    rw [h, map_pow, rightOverlap_x]
    simp [mul_pow, LaurentPolynomial.T_pow, Algebra.smul_def]
  | negSucc n =>
    have hd : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [contractionLeftScale, one_smul]
    change rightOverlap u (NodeLaurent.nodeBasis B u (Int.negSucc n)) =
      (LaurentPolynomial.T (Int.negSucc n) : LaurentPolynomial B)
    have h : NodeLaurent.nodeBasis B u (-((n + 1 : ℕ) : ℤ)) = branchCoordinate u true ^ (n + 1) := by
      rw [NodeLaurent.nodeBasis_apply, NodeLaurent.axisMonomial_neg_nat, map_pow]
      rfl
    rw [hd, h, map_pow, rightOverlap_y, LaurentPolynomial.T_pow]
    congr 1
    omega

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
