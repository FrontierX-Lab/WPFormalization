import Papers.WP.Proof.External.Classical.ActualFreeParameterSquare

/-! Splitting off two parameters in a generic linear form. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations.Hyperplane

variable {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ]

theorem span_prime_of_equiv (e : R ≃+* S) (a : R)
    (h : (Ideal.span {e a}).IsPrime) : (Ideal.span {a}).IsPrime := by
  have hm : (Ideal.map e (Ideal.span {a})).IsPrime := by
    rw [Ideal.map_span, Set.image_singleton]
    exact h
  have hp := Ideal.IsPrime.comap e (K := Ideal.map e (Ideal.span {a}))
  rwa [Ideal.comap_map_of_bijective e e.bijective] at hp

/-- A linear form with two distinguished independent parameters. -/
def linearForm (a b : R) (v : σ → R) : MvPolynomial (Option (Option σ)) R :=
  MvPolynomial.C a * MvPolynomial.X none +
    (MvPolynomial.C b * MvPolynomial.X (some none) +
      ∑ i, MvPolynomial.C (v i) * MvPolynomial.X (some (some i)))

def splitPair (R σ : Type) [CommRing R] :
    MvPolynomial (Option (Option σ)) R ≃+* (MvPolynomial σ R)[X][X] :=
  (MvPolynomial.optionEquivLeft R (Option σ)).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft R σ).toRingEquiv)

theorem splitPair_linearForm (a b : R) (v : σ → R) :
    splitPair R σ (linearForm a b v) =
      C (C (MvPolynomial.C a)) * Polynomial.X +
      C (C (MvPolynomial.C b) * Polynomial.X +
        C (∑ i, MvPolynomial.C (v i) * MvPolynomial.X i)) := by
  simp [splitPair, linearForm, map_sum, map_mul, map_add]

end WP.NefFoundations.Hyperplane
