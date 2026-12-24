import Mathlib.Algebra.Polynomial.Laurent

/-! The intersection of the two actual polynomial Laurent subalgebras is
the constants. This is a coefficient statement, valid also over finite rings. -/
noncomputable section
namespace WP.Geometry.LaurentMatching
open Polynomial LaurentPolynomial
variable {R : Type*} [CommRing R]

theorem coeff_nat (p : Polynomial R) (n : ℕ) : p.toLaurent.coeff (n : ℤ) = p.coeff n :=
  Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

theorem coeff_negative (p : Polynomial R) (n : ℕ) (hn : n ≠ 0) :
    p.toLaurent.coeff (-(n : ℤ)) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  change (m : ℤ) = -(n : ℤ) at hm
  omega

theorem coefficients_of_matching (p q : Polynomial R)
    (h : LaurentPolynomial.invert p.toLaurent = q.toLaurent) (n : ℕ) (hn : n ≠ 0) :
    p.coeff n = 0 ∧ q.coeff n = 0 := by
  have hp := congrArg (fun z : LaurentPolynomial R => z.coeff (-(n : ℤ))) h
  have hq := congrArg (fun z : LaurentPolynomial R => z.coeff (n : ℤ)) h
  constructor
  · simpa only [LaurentPolynomial.invert_apply, neg_neg, coeff_nat,
      coeff_negative _ _ hn] using hp
  · simpa only [LaurentPolynomial.invert_apply, coeff_nat,
      coeff_negative _ _ hn] using hq.symm

theorem existsUnique_constants (p q : Polynomial R)
    (h : LaurentPolynomial.invert p.toLaurent = q.toLaurent) :
    ∃! a : R, p = Polynomial.C a ∧ q = Polynomial.C a := by
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst n; simp
    · rw [(coefficients_of_matching p q h n hn).1, Polynomial.coeff_C_of_ne_zero hn]
  have hq : q = Polynomial.C (q.coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst n; simp
    · rw [(coefficients_of_matching p q h n hn).2, Polynomial.coeff_C_of_ne_zero hn]
  have he : p.coeff 0 = q.coeff 0 := by
    rw [hp, hq] at h
    apply Polynomial.C_injective
    apply Polynomial.toLaurent_injective
    simpa only [Polynomial.toLaurent_C, LaurentPolynomial.invert_C] using h
  refine ⟨p.coeff 0, ⟨hp, he ▸ hq⟩, ?_⟩
  intro a ha
  simpa using (congrArg (fun r : Polynomial R => r.coeff 0) ha.1).symm
end WP.Geometry.LaurentMatching
