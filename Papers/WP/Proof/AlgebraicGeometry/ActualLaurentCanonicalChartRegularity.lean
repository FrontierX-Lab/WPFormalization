import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineLaurentCotangent

/-! Regularity of the actual differential coefficient in the standard
projective-line charts is its genuine Laurent degree condition. -/

noncomputable section
set_option autoImplicit false

open LaurentPolynomial Polynomial

namespace WP.AlgebraicGeometry.ProjectiveH1

open WP.Geometry.NonzeroProjectiveLine

variable {K : Type} [Field K]

private abbrev L := LaurentPolynomial K

private theorem nonnegative_cast_range {k : ℤ} (h : 0 ≤ k) :
    k ∈ Set.range (Nat.castEmbedding : ℕ ↪ ℤ) :=
  ⟨k.toNat, Int.toNat_of_nonneg h⟩

private theorem not_cast_range {k : ℤ} (h : k < 0) :
    k ∉ Set.range (Nat.castEmbedding : ℕ ↪ ℤ) := by
  rintro ⟨n, rfl⟩
  exact Int.not_lt.mpr (Int.natCast_nonneg n) h

private theorem toLaurent_range_iff (l : L (K := K)) :
    l ∈ Set.range (Polynomial.toLaurent : Polynomial K → L (K := K)) ↔
      ∀ k < 0, l.coeff k = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ k hk
    rw [LaurentPolynomial.coeff_toLaurent,
      Finsupp.mapDomain_of_notMem_range _ _ (not_cast_range hk)]
  · intro h
    refine ⟨LaurentPolynomial.trunc l, ?_⟩
    apply LaurentPolynomial.ext
    intro k
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := nonnegative_cast_range hk
      rw [LaurentPolynomial.coeff_toLaurent,
        Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective]
      change ((toFinsuppIso K) (LaurentPolynomial.trunc l)).coeff n = _
      simp only [LaurentPolynomial.trunc, AddMonoidHom.coe_comp, Function.comp_apply,
        RingHom.toAddMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, RingEquiv.apply_symm_apply]
      rfl
    · rw [LaurentPolynomial.coeff_toLaurent,
        Finsupp.mapDomain_of_notMem_range _ _ (not_cast_range (lt_of_not_ge hk)),
        h k (lt_of_not_ge hk)]

/-- A true Laurent coefficient comes from the original positive chart
exactly when its strictly negative coefficients vanish. -/
theorem actualLineLaurent_positive_range_iff (l : L (K := K)) :
    l ∈ Set.range (lineLaurentPolynomial K true) ↔ ∀ k < 0, l.coeff k = 0 := by
  rw [lineLaurent_positive]
  change l ∈ Set.range (Polynomial.toLaurent : Polynomial K → L (K := K)) ↔ _
  exact toLaurent_range_iff l

/-- A true Laurent coefficient comes from the original reciprocal chart
exactly when its strictly positive coefficients vanish. -/
theorem actualLineLaurent_negative_range_iff (l : L (K := K)) :
    l ∈ Set.range (lineLaurentPolynomial K false) ↔ ∀ k > 0, l.coeff k = 0 := by
  rw [lineLaurent_negative]
  constructor
  · rintro ⟨p, rfl⟩ k hk
    change (LaurentPolynomial.invert (lineLaurentPolynomial K true p)).coeff k = 0
    rw [LaurentPolynomial.invert_apply]
    exact (actualLineLaurent_positive_range_iff _).mp ⟨p, rfl⟩ (-k) (by omega)
  · intro h
    obtain ⟨p, hp⟩ := (actualLineLaurent_positive_range_iff (LaurentPolynomial.invert l)).mpr (by
      intro k hk
      rw [LaurentPolynomial.invert_apply]
      exact h (-k) (by omega))
    refine ⟨p, ?_⟩
    change LaurentPolynomial.invert (lineLaurentPolynomial K true p) = l
    rw [hp, LaurentPolynomial.involutive_invert l]

private theorem coefficient_of_mul_T (d k : ℤ) (l : L (K := K)) :
    ((T d : L (K := K)) * l).coeff k = l.coeff (k - d) := by
  rw [show k = d + (k - d) by omega, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  congr 2
  omega

/-- Regular reciprocal-chart coefficients written in the original positive
differential frame have exactly the original inverse-coordinate shift. -/
theorem actualLineLaurent_negative_differential_range_iff (l : L (K := K)) :
    (∃ p : Polynomial K, -(T (-2) : L (K := K)) * lineLaurentPolynomial K false p = l) ↔
      ∀ k ≥ -1, l.coeff k = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ k hk
    rw [neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coefficient_of_mul_T, neg_eq_zero]
    exact (actualLineLaurent_negative_range_iff _).mp ⟨p, rfl⟩ _ (by omega)
  · intro h
    let w := -((T 2 : L (K := K)) * l)
    obtain ⟨p, hp⟩ := (actualLineLaurent_negative_range_iff w).mpr (by
      intro k hk
      change (-((T 2 : L (K := K)) * l)).coeff k = 0
      rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coefficient_of_mul_T, neg_eq_zero]
      exact h _ (by omega))
    refine ⟨p, ?_⟩
    rw [hp]
    change -(T (-2) : L (K := K)) * (-((T 2 : L (K := K)) * l)) = l
    rw [neg_mul_neg, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul]

end WP.AlgebraicGeometry.ProjectiveH1
