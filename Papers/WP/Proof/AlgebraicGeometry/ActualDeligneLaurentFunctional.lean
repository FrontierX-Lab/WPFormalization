import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineGenuineLaurentDual

/-! A ground functional of finite Laurent support on each cyclic submodule
is the residue of a Laurent-linear functional, with no freeness hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {K : Type} [Field K]

variable {M : Type} [AddCommGroup M] [Module K M] [Module (LaurentPolynomial K) M]
    [IsScalarTower K (LaurentPolynomial K) M]

private theorem coeff_shift (p : LaurentPolynomial K) (n k : ℤ) :
    (T n * p).coeff k = p.coeff (k - n) := by
  let j := -1 - k
  have he : k = -1 - j := by dsimp [j]; omega
  have hz : k - n = -1 - (n + j) := by dsimp [j]; omega
  rw [hz, ← actualLaurentResiduePairing_T, he, ← actualLaurentResiduePairing_T, T_add]
  change (T n * p * T j).coeff (-1) = (p * (T n * T j)).coeff (-1)
  rw [mul_comm (T n) p, mul_assoc]

set_option maxHeartbeats 750000 in
-- Form the representing Laurent polynomial by reading all translations of the residue.
theorem represents (v : Module.Dual K M) (hv : ∀ x : M,
    (Function.support (fun k : ℤ => v ((T (-1 - k) : LaurentPolynomial K) • x))).Finite) :
    ∃ l : Module.Dual (LaurentPolynomial K) M, ∀ x, (l x).coeff (-1) = v x := by
  let p (x : M) : LaurentPolynomial K :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm (Finsupp.ofSupportFinite _ (hv x))
  have hp (x : M) (k : ℤ) : (p x).coeff k = v ((T (-1 - k) : LaurentPolynomial K) • x) := by
    change Finsupp.ofSupportFinite _ (hv x) k = _
    rw [Finsupp.ofSupportFinite_coe]
  have ha (x y : M) : p (x + y) = p x + p y := by
    ext k
    rw [hp, smul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hp]
  have hm (a : LaurentPolynomial K) (x : M) : p (a • x) = a • p x := by
    induction a using LaurentPolynomial.induction_on' with
    | add a b h₁ h₂ => rw [add_smul, add_smul, ha, h₁, h₂]
    | C_mul_T n b =>
      rw [mul_smul, mul_smul, C_eq_algebraMap, IsScalarTower.algebraMap_smul,
        IsScalarTower.algebraMap_smul, smul_eq_mul (T n)]
      ext k
      rw [hp, smul_comm, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        coeff_shift, hp, ← mul_smul, ← T_add, show -1 - k + n = -1 - (k - n) by omega]
  refine ⟨⟨⟨p, ha⟩, hm⟩, fun x => ?_⟩
  change (p x).coeff (-1) = _
  rw [hp, sub_self, T_zero, one_smul]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
