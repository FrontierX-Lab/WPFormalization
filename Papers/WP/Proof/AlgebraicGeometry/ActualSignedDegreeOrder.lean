import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeComposition

/-! A unit on the punctured principal chart has an integral order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

/-- Separate the power of a prime parameter from a unit on its complement. -/
theorem away_unit {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    {t : R} (ht : Prime t) [IsLocalization.Away t S] {x : S} (hx : IsUnit x) :
    ∃ (a b : ℕ) (u : Rˣ), x * algebraMap R S t ^ a = algebraMap R S (u * t ^ b) := by
  obtain ⟨a, p, hp⟩ := IsLocalization.Away.surj t x
  obtain ⟨c, q, hq⟩ := IsLocalization.Away.surj t (↑hx.unit⁻¹ : S)
  have hpq : p * q = t ^ (a + c) := by
    apply IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ht.ne_zero)
    rw [map_mul, ← hp, ← hq, mul_mul_mul_comm, hx.mul_val_inv, one_mul, map_pow, pow_add]
  obtain ⟨b, _, hb⟩ := (dvd_prime_pow ht (a + c)).mp ⟨q, hpq.symm⟩
  obtain ⟨u, hu⟩ := hb.symm
  exact ⟨a, b, u, by rw [hp, mul_comm (u : R), hu]⟩

abbrev restrict {W T : X.Opens} (h : T ≤ W) := X.presheaf.map (homOfLE h).op

theorem chart_unit [IsIntegral X] {W : X.Opens} [Nonempty W] (hW : IsAffineOpen W)
    {t : Γ(X, W)} (ht : Prime t) (h : X.basicOpen t = V) {x : Γ(X, V)} (hx : IsUnit x) :
    ∃ (a b : ℕ) (u : Γ(X, W)ˣ), x * restrict (h.ge.trans (X.basicOpen_le t)) t ^ a =
      restrict (h.ge.trans (X.basicOpen_le t)) (u * t ^ b) := by
  subst V
  let _ : Algebra Γ(X, W) Γ(X, X.basicOpen t) := (restrict (X.basicOpen_le t)).hom.toAlgebra
  let _ : IsLocalization.Away t Γ(X, X.basicOpen t) := hW.isLocalization_basicOpen t
  exact away_unit ht hx

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
