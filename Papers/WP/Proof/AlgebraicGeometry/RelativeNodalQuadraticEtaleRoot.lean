import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodalQuadraticFactorization

/-! An actual étale coefficient extension splits the nodal quadratic at the selected prime. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R]

private def nodalQuadraticPolynomial (a b c : R) : R[X] := X ^ 2 + (C (-b) * X + C (a * c))

/-- The coefficient quadratic with its derivative inverted, for the actual standard étale chart. -/
def nodalQuadraticEtalePair (a b c : R) : StandardEtalePair R :=
  ⟨nodalQuadraticPolynomial a b c, monic_X_pow_add (by
    apply lt_of_le_of_lt (degree_add_le_of_degree_le (degree_C_mul_X_le _) (degree_C_le.trans zero_le_one))
    decide), (nodalQuadraticPolynomial a b c).derivative, 1, 0, 1, by simp⟩

private theorem nodalQuadraticEtalePair_hasResidueRoot (a b c : R) (I : Ideal R) [I.IsPrime]
    (ha : a ∈ I) (hb : b ∉ I) (hc : c ∈ I) :
    (nodalQuadraticEtalePair a b c).HasMap (algebraMap R I.ResidueField b) := by
  have hA : algebraMap R I.ResidueField a = 0 := by
    change a ∈ RingHom.ker (algebraMap R I.ResidueField)
    rw [Ideal.ker_algebraMap_residueField]
    exact ha
  have hC : algebraMap R I.ResidueField c = 0 := by
    change c ∈ RingHom.ker (algebraMap R I.ResidueField)
    rw [Ideal.ker_algebraMap_residueField]
    exact hc
  have hB : algebraMap R I.ResidueField b ≠ 0 := by
    change b ∉ RingHom.ker (algebraMap R I.ResidueField)
    rwa [Ideal.ker_algebraMap_residueField]
  constructor
  · change aeval (algebraMap R I.ResidueField b) (nodalQuadraticPolynomial a b c) = 0
    simp [nodalQuadraticPolynomial, hA, hC, pow_two]
  · change IsUnit (aeval (algebraMap R I.ResidueField b) (nodalQuadraticPolynomial a b c).derivative)
    have hValue : aeval (algebraMap R I.ResidueField b) (nodalQuadraticPolynomial a b c).derivative =
        algebraMap R I.ResidueField b := by
      simp [nodalQuadraticPolynomial, derivative_mul]
      ring
    rw [hValue]
    exact isUnit_iff_ne_zero.mpr hB

/-- In the actual étale extension localized at the chosen unit root, the root equation holds and specializes to the prescribed original off-diagonal coefficient. -/
theorem nodalQuadraticEtale_unitRoot (a b c : R) (I : Ideal R) [I.IsPrime]
    (ha : a ∈ I) (hb : b ∉ I) (hc : c ∈ I) :
    let Q := nodalQuadraticEtalePair a b c
    let E := Localization.Away Q.X
    ∃ t : Eˣ, ∃ e : E →ₐ[R] I.ResidueField, Algebra.Etale R E ∧
      (t : E) ^ 2 - algebraMap R E b * t + algebraMap R E a * algebraMap R E c = 0 ∧
      e t = algebraMap R I.ResidueField b := by
  intro Q E
  let k := I.ResidueField
  let r := algebraMap R k b
  let f := Q.lift r (nodalQuadraticEtalePair_hasResidueRoot a b c I ha hb hc)
  have hB : IsUnit r := isUnit_iff_ne_zero.mpr (by
    change b ∉ RingHom.ker (algebraMap R k)
    rwa [Ideal.ker_algebraMap_residueField])
  have hf : f Q.X = r := Q.lift_X _ _
  have hPowers (x : Submonoid.powers Q.X) : IsUnit (f x) := by
    rcases x with ⟨x, n, rfl⟩
    rw [map_pow, hf]
    exact hB.pow n
  let e : E →ₐ[R] k := IsLocalization.liftAlgHom (M := Submonoid.powers Q.X) hPowers
  let t : Eˣ := (IsLocalization.Away.algebraMap_isUnit (S := E) Q.X).unit
  have ht : (t : E) = algebraMap Q.Ring E Q.X := (IsLocalization.Away.algebraMap_isUnit (S := E) Q.X).unit_spec
  refine ⟨t, e, inferInstance, ?_, ?_⟩
  · have h := (Q.hasMap_X.map (IsScalarTower.toAlgHom R Q.Ring E)).1
    change aeval (algebraMap Q.Ring E Q.X) (nodalQuadraticPolynomial a b c) = 0 at h
    simpa only [ht, nodalQuadraticPolynomial, map_pow, map_add, map_mul, aeval_X, aeval_C, map_neg, sub_eq_add_neg,
      neg_mul, add_assoc] using h
  · rw [ht]
    exact (IsLocalization.lift_eq hPowers Q.X).trans hf

/-- On that actual étale neighborhood the original nodal quadratic is the product of its two linear coordinate factors. -/
theorem nodalQuadraticEtale_factor (a b c u v : R) (I : Ideal R) [I.IsPrime]
    (ha : a ∈ I) (hb : b ∉ I) (hc : c ∈ I) :
    let E := Localization.Away (nodalQuadraticEtalePair a b c).X
    ∃ U V : E, U * V = algebraMap R E (a * u ^ 2 + b * u * v + c * v ^ 2) := by
  intro E
  obtain ⟨t, _, _, h, _⟩ := nodalQuadraticEtale_unitRoot a b c I ha hb hc
  refine ⟨algebraMap R E u + (↑t⁻¹ : E) * algebraMap R E c * algebraMap R E v,
    algebraMap R E a * algebraMap R E u + (t : E) * algebraMap R E v, ?_⟩
  simpa only [map_add, map_mul, map_pow] using nodalQuadratic_factor_of_unit_root
    (algebraMap R E a) (algebraMap R E b) (algebraMap R E c) (algebraMap R E u) (algebraMap R E v) t h

end WP.AlgebraicGeometry
