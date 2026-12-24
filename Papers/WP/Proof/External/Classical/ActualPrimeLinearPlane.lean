import Papers.WP.Proof.External.Classical.ActualLinearPrimeByEvaluation

/-! A linear equation in two independent parameters with arbitrary polynomial tail. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations.Hyperplane

variable {R : Type} [CommRing R] [IsDomain R] {a b : R}

omit [IsDomain R] in
/-- Compare the coefficients from the top down, so the lower-order
term places no restriction on the regularity criterion. -/
theorem RegularMod.linear (h : RegularMod a b) (c : R) :
    RegularMod (C a) (C b * Polynomial.X + C c) := by
  intro p hp
  apply (C_dvd_iff_dvd_coeff a p).mpr
  intro n
  by_cases hn : n ≤ p.natDegree + 1
  · induction hn using Nat.decreasingInduction with
    | self =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
    | of_succ n _ ih =>
      have hh := (C_dvd_iff_dvd_coeff _ _).mp hp (n + 1)
      rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul] at hh
      exact h _ ((dvd_add_left (dvd_mul_of_dvd_right ih c)).mp hh)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

omit [IsDomain R] in
theorem RegularMod.multivariate (h : RegularMod a b) (σ : Type) :
    RegularMod (MvPolynomial.C (σ := σ) a) (MvPolynomial.C b) := by
  intro p hp
  apply (MvPolynomial.C_dvd_iff_dvd_coeff a p).mpr
  intro n
  apply h
  rw [← MvPolynomial.coeff_C_mul]
  exact (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp hp n

/-- Over a domain the equation aX + bY + c has a domain quotient as soon as
a,b are a regular pair. Its remaining coefficients need no hypotheses. -/
theorem prime_plane_ideal (ha : a ≠ 0) (h : RegularMod a b) (c : R) :
    (Ideal.span {C (C a) * Polynomial.X + C (C b * Polynomial.X + C c)}).IsPrime :=
  prime_linear_ideal (C_ne_zero.mpr ha) (h.linear c)

/-- All extra parameters can be adjoined before selecting the first two. -/
theorem prime_plane_with_tail (ha : a ≠ 0) (h : RegularMod a b)
    {σ : Type} (c : MvPolynomial σ R) :
    (Ideal.span {C (C (MvPolynomial.C a)) * Polynomial.X +
      C (C (MvPolynomial.C b) * Polynomial.X + C c)}).IsPrime :=
  prime_plane_ideal ((map_ne_zero_iff _ (MvPolynomial.C_injective σ R)).mpr ha)
    (h.multivariate σ) c

end WP.NefFoundations.Hyperplane
