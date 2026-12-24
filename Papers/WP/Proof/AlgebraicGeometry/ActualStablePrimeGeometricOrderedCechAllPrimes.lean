import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeGeometricEventualCechFromComparisons

/-! Collect the actual geometric comparison bounds on all original primes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev Z := Spec (CommRingCat.of R)
private abbrev k (z : Z (R := R)) := AlgebraicClosure z.asIdeal.ResidueField
private abbrev G (z : Z (R := R)) :=
  cartesianStableFamily F (actualRankOnePrimeGeometricBase (R := R) z)
private abbrev O (i : Fin A.size) := (A.opens i).val

/-- The original family supplies its exact normalized canonical and
logarithmic comparisons on the actual geometric fibre of each prime. -/
def ActualStablePrimeGeometricNormalizedComparisons
    (hChar : ∀ z : Z (R := R), CharZero (k z)) : Prop :=
  ∀ z : Z (R := R), let _ := hChar z
    ∃ (m : ℕ) (e : Fin (m + 1) ≃ IrreducibleComponent (G F z).prestable.curve),
      ActualStableNormalizedCanonicalConductorComparison (G F z) e ∧
        Nonempty (ActualStableNormalizedLogarithmicSpecialDivisorComparison (G F z) e)

/-- The two original normalized comparisons on all geometric primes
supply the exact eventual positive Čech hypothesis for every original
prime-local lifting complex. -/
theorem exists_actualStablePrimeGeometricOrderedCech_all_positiveExact
    (hRange : 2 < 2 * g + n) (hChar : ∀ z : Z (R := R), CharZero (k z))
    (hCompare : ActualStablePrimeGeometricNormalizedComparisons F hChar) :
    ∃ m : Z (R := R) → ℕ, ∀ z d, m z ≤ d →
      actualOrderedCechPositiveExact
        (actualRankOnePrimeGeometricOrderedCech F.prestable.projection (O F A)
          A.frame A.covers z d) := by
  have h (z : Z (R := R)) : ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      actualOrderedCechPositiveExact
        (actualRankOnePrimeGeometricOrderedCech F.prestable.projection (O F A)
          A.frame A.covers z d) := by
    let _ := hChar z
    obtain ⟨m, e, hCan, ⟨hLog⟩⟩ := hCompare z
    exact exists_actualStablePrimeGeometricOrderedCech_positiveExact_of_normalizedComparisons
      F A z e hRange hCan hLog
  choose m hBound using h
  exact ⟨m, hBound⟩

end WP.AlgebraicGeometry.MarkedCurves
