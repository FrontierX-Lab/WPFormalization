import Papers.WP.Proof.External.Classical.ActualIntegralMembersFromAffinePencils

/-! Elimination for a linear form over an arbitrary domain without factoriality. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.NefFoundations.Hyperplane

variable {R : Type} [CommRing R] [IsDomain R] {a b : R}

/-- The second element is regular modulo the first. -/
def RegularMod {S : Type} [CommRing S] (x y : S) : Prop :=
  ∀ c : S, x ∣ y * c → x ∣ c

omit [IsDomain R] in
/-- A regular pair remains regular after adjoining a polynomial variable. -/
theorem RegularMod.polynomial (h : RegularMod a b) : RegularMod (C a) (C b) := by
  intro p hp
  apply (C_dvd_iff_dvd_coeff a p).mpr
  intro n
  apply h
  rw [← coeff_C_mul]
  exact (C_dvd_iff_dvd_coeff _ _).mp hp n

/-- The leading coefficient of the linear form is regular modulo that form. -/
theorem RegularMod.linear_cancel (ha : a ≠ 0) (h : RegularMod a b) :
    RegularMod (C a * Polynomial.X + C b) (C a) := by
  rintro p ⟨q, hq⟩
  have hb : C a ∣ C b * q := by
    refine ⟨p - Polynomial.X * q, ?_⟩
    rw [mul_sub, hq]
    ring
  obtain ⟨t, ht⟩ := h.polynomial q hb
  exact ⟨t, mul_left_cancel₀ (C_ne_zero.mpr ha) (by rw [hq, ht]; ring)⟩

omit [IsDomain R] in
/-- Horner recursion reduces every polynomial to a constant modulo the
linear relation after multiplying by a power of its leading coefficient. -/
theorem linear_reduction (a b : R) (p : R[X]) :
    ∃ (n : ℕ) (r : R) (q : R[X]), C a ^ n * p = C r + (C a * Polynomial.X + C b) * q := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨0, 0, 0, by simp⟩
  | MC p t _ _ ih =>
    obtain ⟨n, r, q, hq⟩ := ih
    refine ⟨n, r + a ^ n * t, q, ?_⟩
    rw [mul_add, hq, map_add, map_mul, map_pow]
    ring
  | MX p _ ih =>
    obtain ⟨n, r, q, hq⟩ := ih
    refine ⟨n + 1, -(b * r), C r + C a * Polynomial.X * q, ?_⟩
    rw [show C a ^ (n + 1) * (p * Polynomial.X) =
      C a * Polynomial.X * (C a ^ n * p) by ring, hq,
      map_neg, map_mul]
    ring

end WP.NefFoundations.Hyperplane
