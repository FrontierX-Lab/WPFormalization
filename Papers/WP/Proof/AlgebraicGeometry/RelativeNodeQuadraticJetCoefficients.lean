import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJet

/-! Reading the actual degree-two coefficients of a binary polynomial jet. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

/-- Multiplying a binary jet by a degree-two monomial leaves only its true zero-section value in degree two. -/
theorem relativeNodeQuadraticJetCoeff_mul_monomial
    {K : Type*} [CommRing K] (a b : Fin 2 →₀ ℕ)
    (ha : a.degree = 2) (hb : b.degree = 2) (q : RelativeNodeQuadraticJet K) :
    relativeNodeQuadraticJetCoeff K a (by rw [ha]; decide)
      (q * Ideal.Quotient.mk _ (MvPolynomial.monomial b 1)) =
      if a = b then relativeNodeQuadraticJetEvaluate K q else 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← map_mul, relativeNodeQuadraticJetCoeff_mk,
    relativeNodeQuadraticJetEvaluate_mk, MvPolynomial.coeff_mul_monomial']
  by_cases h : a = b
  · subst b
    simp only [le_refl, ite_eq_left, tsub_self, mul_one, MvPolynomial.constantCoeff_eq]
  · have hn : ¬ b ≤ a := by
      intro hle
      have hDeg : (a - b).degree + b.degree = a.degree := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      rw [ha, hb] at hDeg
      have hZero : (a - b).degree = 0 := Nat.add_right_cancel (hDeg.trans (Nat.zero_add 2).symm)
      exact h (le_antisymm (tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff _).mp hZero)) hle)
    rw [ite_eq_right h, ite_eq_right hn]

/-- The binary jet distinguishes the actual constant coefficients of three distinct quadratic monomials. -/
theorem relativeNodeQuadraticJet_monomialRelation
    {K : Type*} [CommRing K] (a b c : Fin 2 →₀ ℕ)
    (ha : a.degree = 2) (hb : b.degree = 2) (hc : c.degree = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (α β γ : RelativeNodeQuadraticJet K)
    (h : α * Ideal.Quotient.mk _ (MvPolynomial.monomial a 1) +
        β * Ideal.Quotient.mk _ (MvPolynomial.monomial b 1) +
        γ * Ideal.Quotient.mk _ (MvPolynomial.monomial c 1) =
      Ideal.Quotient.mk _ (MvPolynomial.monomial b 1)) :
    relativeNodeQuadraticJetEvaluate K α = 0 ∧
      relativeNodeQuadraticJetEvaluate K β = 1 ∧ relativeNodeQuadraticJetEvaluate K γ = 0 := by
  let m (i : Fin 2 →₀ ℕ) : RelativeNodeQuadraticJet K :=
    Ideal.Quotient.mk _ (MvPolynomial.monomial i 1)
  have h' : α * m a + β * m b + γ * m c = 1 * m b := (one_mul (m b)).symm ▸ h
  have hh (i j : Fin 2 →₀ ℕ) (hi : i.degree = 2) (hj : j.degree = 2)
      (q : RelativeNodeQuadraticJet K) :
      relativeNodeQuadraticJetCoeff K i (by rw [hi]; decide) (q * m j) =
        if i = j then relativeNodeQuadraticJetEvaluate K q else 0 :=
    relativeNodeQuadraticJetCoeff_mul_monomial i j hi hj q
  have hA := congrArg (relativeNodeQuadraticJetCoeff K a (by rw [ha]; decide)) h'
  have hB := congrArg (relativeNodeQuadraticJetCoeff K b (by rw [hb]; decide)) h'
  have hC := congrArg (relativeNodeQuadraticJetCoeff K c (by rw [hc]; decide)) h'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_add, hh a a ha ha, hh a b ha hb, hh a c ha hc, ite_true,
      ite_eq_right hab, ite_eq_right hac, add_zero] using hA
  · simpa only [map_add, hh b a hb ha, hh b b hb hb, hh b c hb hc, ite_eq_right hab.symm,
      ite_true, ite_eq_right hbc, zero_add, add_zero, map_one] using hB
  · simpa only [map_add, hh c a hc ha, hh c b hc hb, hh c c hc hc, ite_eq_right hac.symm,
      ite_eq_right hbc.symm, ite_true, zero_add] using hC

end WP.AlgebraicGeometry
