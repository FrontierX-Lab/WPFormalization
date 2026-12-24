import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentTransitionFiniteProjective

/-! The two polynomial coefficient modules realize the positive and
negative Laurent lattices in the original overlap coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp LaurentPolynomial Polynomial

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

private def exponents (i : Bool) : Set (J × ℤ) :=
  if i then {p | 0 ≤ p.2} else {p | p.2 ≤ 0}

private def exponent (i : Bool) (n : ℕ) : ℤ := if i then n else -(n : ℤ)

private theorem exponent_mem (i : Bool) (a : J) (n : ℕ) :
    (a, exponent i n) ∈ exponents i := by
  cases i <;> simp [exponents, exponent]

private def exponentEquiv (i : Bool) : J × ℕ ≃ exponents (J := J) i where
  toFun p := ⟨(p.1, exponent i p.2), exponent_mem i p.1 p.2⟩
  invFun p := (p.1.1, (if i then p.1.2 else -p.1.2).toNat)
  left_inv p := by cases i <;> simp [exponent]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := p.property
      cases i
      · have h' : p.1.2 ≤ 0 := h
        change -(((-p.1.2).toNat : ℕ) : ℤ) = p.1.2
        rw [Int.toNat_of_nonneg (neg_nonneg.mpr h')]
        simp
      · have h' : 0 ≤ p.1.2 := h
        exact Int.toNat_of_nonneg h'

private def polynomialCoeff : R[X] ≃ₗ[R] ℕ →₀ R :=
  (Polynomial.toFinsuppIsoAlg R).toLinearEquiv.trans (AddMonoidAlgebra.coeffLinearEquiv R)

/-- Polynomial vector coefficients, read in the original signed degree
lattice of the corresponding projective chart. -/
def actualPolynomialLaurentChartCoordinates (i : Bool) :
    (J →₀ R[X]) ≃ₗ[R] Finsupp.supported R R (exponents (J := J) i) :=
  (Finsupp.mapRange.linearEquiv polynomialCoeff).trans
    ((Finsupp.curryLinearEquiv R).symm.trans
      ((Finsupp.domLCongr (exponentEquiv i)).trans (Finsupp.supportedEquivFinsupp _).symm))

private def chartMap (i : Bool) : R[X] →ₗ[R] LaurentPolynomial R :=
  if i then Polynomial.toLaurentAlg.toLinearMap
  else LaurentPolynomial.invert.toLinearMap.comp Polynomial.toLaurentAlg.toLinearMap

private theorem chartMap_monomial (i : Bool) (n : ℕ) (r : R) :
    chartMap i (Polynomial.monomial n r) = LaurentPolynomial.C r * T (exponent i n) := by
  cases i <;> simp [chartMap, exponent]

private theorem polynomialCoordinates_single (i : Bool) (a : J) (n : ℕ) (r : R) :
    (actualPolynomialLaurentChartCoordinates i (Finsupp.single a (Polynomial.monomial n r)) :
      J × ℤ →₀ R) = Finsupp.single (a, exponent i n) r := by
  classical
  change (((Finsupp.supportedEquivFinsupp _) : _ ≃ₗ[R] _).symm
    (Finsupp.domLCongr (exponentEquiv i)
      ((Finsupp.curryLinearEquiv R).symm (Finsupp.mapRange.linearEquiv polynomialCoeff
        (Finsupp.single a (Polynomial.monomial n r))))) : J × ℤ →₀ R) = _
  have hp : polynomialCoeff (Polynomial.monomial n r) = Finsupp.single n r := by
    ext k
    change (Polynomial.monomial n r).coeff k = _
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, hp]
  have hc : (Finsupp.curryLinearEquiv R).symm (Finsupp.single a (Finsupp.single n r)) =
      Finsupp.single (a, n) r := by
    ext ⟨b, k⟩
    rw [Finsupp.curryLinearEquiv_symm_apply_apply]
    by_cases h : a = b
    · subst b
      simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, ite_true]
    · simp [h]
  rw [hc, Finsupp.domLCongr_single, Finsupp.supportedEquivFinsupp_symm_single]
  rfl

private theorem laurentCoordinates_single (a : J) (k : ℤ) (r : R) :
    actualFreeLaurentCoefficients (Finsupp.single a (LaurentPolynomial.C r * T k)) =
      Finsupp.single (a, k) r := by
  classical
  ext ⟨b, m⟩
  change (Finsupp.single a (LaurentPolynomial.C r * T k) b).coeff m = _
  by_cases h : a = b
  · subst b
    rw [Finsupp.single_eq_same, ← LaurentPolynomial.single_eq_C, LaurentPolynomial.T,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    change Finsupp.single k r m = Finsupp.single (a, k) r (a, m)
    simp only [Finsupp.single_apply, Prod.mk.injEq, true_and]
  · simp [h]

/-- The actual chart restriction agrees with the induced inclusion from the
positive or negative Laurent lattice. -/
theorem actualPolynomialLaurentChartCoordinates_restrict (i : Bool) (v : J →₀ R[X]) :
    (actualPolynomialLaurentChartCoordinates i v : J × ℤ →₀ R) =
      actualFreeLaurentCoefficients ((Finsupp.mapRange.linearMap (chartMap i)) v) := by
  classical
  let u := (Submodule.subtype _).comp
    (actualPolynomialLaurentChartCoordinates (R := R) (J := J) i).toLinearMap
  let w := (actualFreeLaurentCoefficients (R := R) (J := J)).toLinearMap.comp
    (Finsupp.mapRange.linearMap (chartMap i))
  change u v = w v
  have he : u = w := by
    apply Finsupp.lhom_ext
    intro a b
    induction b using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [Finsupp.single_add, map_add, map_add, hf, hg]
    | monomial n r =>
      change (actualPolynomialLaurentChartCoordinates i
        (Finsupp.single a (Polynomial.monomial n r)) : J × ℤ →₀ R) =
        actualFreeLaurentCoefficients (Finsupp.mapRange (chartMap i) (map_zero _)
          (Finsupp.single a (Polynomial.monomial n r)))
      rw [polynomialCoordinates_single, Finsupp.mapRange_single, chartMap_monomial,
        laurentCoordinates_single]
  rw [he]

/-- The original signed polynomial scalar map into the Laurent chart. -/
abbrev actualPolynomialLaurentChartScalar (i : Bool) : R[X] →ₗ[R] LaurentPolynomial R :=
  chartMap i

/-- The literal localization embedding of the polynomial coefficients
in the free Laurent chart with the same signed coordinate. -/
abbrev actualPolynomialLaurentChartRestriction (i : Bool) :
    (J →₀ R[X]) →ₗ[R] (J →₀ LaurentPolynomial R) :=
  Finsupp.mapRange.linearMap (chartMap i)

/-- An endomorphism that preserves the actual polynomial chart
preserves the corresponding original signed Laurent lattice. -/
theorem actualFreeLaurentEndomorphismInCoefficients_mapsTo_chart
    (i : Bool) (g : (J →₀ LaurentPolynomial R) →ₗ[LaurentPolynomial R] (J →₀ LaurentPolynomial R))
    (p : (J →₀ R[X]) →ₗ[R] (J →₀ R[X]))
    (h : ∀ v, g (actualPolynomialLaurentChartRestriction i v) =
      actualPolynomialLaurentChartRestriction i (p v))
    (x : Finsupp.supported R R (exponents (J := J) i)) :
    actualFreeLaurentEndomorphismInCoefficients g x.val ∈
      Finsupp.supported R R (exponents (J := J) i) := by
  let e := actualPolynomialLaurentChartCoordinates (R := R) (J := J) i
  let y := e.symm x
  have h₀ : x.val = actualFreeLaurentCoefficients (actualPolynomialLaurentChartRestriction i y) :=
    congrArg Subtype.val (e.apply_symm_apply x).symm |>.trans
      (actualPolynomialLaurentChartCoordinates_restrict i y)
  have h₁ : actualFreeLaurentEndomorphismInCoefficients g x.val =
      (e (p y)).val := by
    rw [h₀]
    change actualFreeLaurentCoefficients (g (actualFreeLaurentCoefficients.symm
      (actualFreeLaurentCoefficients (actualPolynomialLaurentChartRestriction i y)))) = _
    rw [LinearEquiv.symm_apply_apply, h]
    exact (actualPolynomialLaurentChartCoordinates_restrict i (p y)).symm
  rw [h₁]
  exact (e (p y)).property

end WP.AlgebraicGeometry
