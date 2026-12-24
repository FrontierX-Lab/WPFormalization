import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveScheme
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient

/-! Scalar change of the original homogeneous equation and its graded components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped TensorProduct WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (A B : R)

private abbrev A' := algebraMap R S A
private abbrev B' := algebraMap R S B
private abbrev Q := CoordinateRing R A B
private abbrev Q' := CoordinateRing S (A' R S A) (B' R S B)
private abbrev polynomialMap : Ambient R →+* Ambient S := MvPolynomial.map (algebraMap R S)
private abbrev polyEquiv : S ⊗[R] Ambient R ≃ₐ[S] Ambient S :=
  MvPolynomial.algebraTensorAlgEquiv R S

theorem equation_map : polynomialMap R S (equation R A B) = equation S (A' R S A) (B' R S B) := by
  simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]

private theorem equationIdeal_tensor : equationIdeal S (A' R S A) (B' R S B) =
    ((equationIdeal R A B).map (Algebra.TensorProduct.includeRight (R := R) (A := S))).map
      (polyEquiv R S).toRingHom := by
  let incl : Ambient R →+* S ⊗[R] Ambient R := Algebra.TensorProduct.includeRight.toRingHom
  let changeCoeff : S ⊗[R] Ambient R →+* Ambient S := (polyEquiv R S).toRingHom
  change _ = ((equationIdeal R A B).map incl).map changeCoeff
  rw [Ideal.map_map incl changeCoeff]
  have he : changeCoeff.comp incl = polynomialMap R S := by
    apply RingHom.ext
    intro p
    change polyEquiv R S ((1 : S) ⊗ₜ[R] p) = polynomialMap R S p
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rw [he]
  simp only [equationIdeal, Ideal.map_span, Set.image_singleton, equation_map]

/-- Tensoring the original coordinate algebra changes the two coefficients of its equation. -/
def coordinateRingScalarEquiv : S ⊗[R] Q R A B ≃ₐ[S] Q' R S A B :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S (Ambient R) S (equationIdeal R A B)).trans
    (Ideal.quotientEquivAlg _ _ (polyEquiv R S) (equationIdeal_tensor R S A B))

theorem coordinateRingScalarEquiv_tmul (s : S) (p : Ambient R) :
    coordinateRingScalarEquiv R S A B (s ⊗ₜ[R] Ideal.Quotient.mk (equationIdeal R A B) p) =
      Ideal.Quotient.mk (equationIdeal S (A' R S A) (B' R S B)) (s • polynomialMap R S p) := by
  rw [coordinateRingScalarEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  rw [Ideal.quotientEquivAlg_mk, MvPolynomial.algebraTensorAlgEquiv_tmul]

private theorem coordinateRingScalarEquiv_tmul_mem (n : ℕ) (s : S) {q : Q R A B}
    (hq : q ∈ grading R A B n) :
    coordinateRingScalarEquiv R S A B (s ⊗ₜ[R] q) ∈ grading S (A' R S A) (B' R S B) n := by
  obtain ⟨p, hp, rfl⟩ := hq
  change coordinateRingScalarEquiv R S A B
    (s ⊗ₜ[R] Ideal.Quotient.mk (equationIdeal R A B) p) ∈ _
  rw [coordinateRingScalarEquiv_tmul]
  have hm : polynomialMap R S p ∈ ambientGrading S n := MvPolynomial.IsHomogeneous.map hp _
  exact ⟨s • polynomialMap R S p, (ambientGrading S n).smul_mem s hm, rfl⟩

private theorem coordinateRingScalarEquiv_symm_monomial_mem (n : ℕ) {d : Fin 3 →₀ ℕ}
    (hd : d.degree = n) (s : S) :
    (coordinateRingScalarEquiv R S A B).symm
      (Ideal.Quotient.mk (equationIdeal S (A' R S A) (B' R S B)) (monomial d s)) ∈
      (grading R A B n).baseChange S := by
  have h : coordinateRingScalarEquiv R S A B
      (s ⊗ₜ[R] Ideal.Quotient.mk (equationIdeal R A B) (monomial d (1 : R))) =
      Ideal.Quotient.mk (equationIdeal S (A' R S A) (B' R S B)) (monomial d s) := by
    rw [coordinateRingScalarEquiv_tmul, MvPolynomial.map_monomial, map_one,
      smul_monomial, smul_eq_mul, mul_one]
  rw [← h, AlgEquiv.symm_apply_apply]
  exact Submodule.tmul_mem_baseChange_of_mem s
    (show Ideal.Quotient.mk (equationIdeal R A B) (monomial d (1 : R)) ∈ grading R A B n from
      ⟨monomial d 1, isHomogeneous_monomial 1 hd, rfl⟩)

/-- The original coordinate-ring equivalence identifies every scalar-extended graded piece. -/
theorem coordinateRingScalarEquiv_mem_grade (n : ℕ) (q : S ⊗[R] Q R A B) :
    coordinateRingScalarEquiv R S A B q ∈ grading S (A' R S A) (B' R S B) n ↔
      q ∈ (grading R A B n).baseChange S := by
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← (coordinateRingScalarEquiv R S A B).symm_apply_apply q, ← he, p.as_sum,
      map_sum, map_sum]
    apply Submodule.sum_mem
    intro d hd
    apply coordinateRingScalarEquiv_symm_monomial_mem
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  · let f := (coordinateRingScalarEquiv R S A B).toLinearMap
    have h : (grading R A B n).baseChange S ≤ (grading S (A' R S A) (B' R S B) n).comap f := by
      rw [Submodule.baseChange_eq_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact coordinateRingScalarEquiv_tmul_mem R S A B n 1 hx
    intro hq
    change q ∈ (grading S (A' R S A) (B' R S B) n).comap f
    exact h hq

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
