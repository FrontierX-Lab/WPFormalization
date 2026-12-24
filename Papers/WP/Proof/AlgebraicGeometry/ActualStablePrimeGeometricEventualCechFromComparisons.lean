import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeGeometricInheritedCech
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricLogarithmicEventualCechFromComparisons

/-! Eventual positive exactness in the original prime-geometric
ordered complex follows from its literal normalized line comparisons. -/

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
  (z : Spec (CommRingCat.of R))

private abbrev G := cartesianStableFamily F (actualRankOnePrimeGeometricBase (R := R) z)
private abbrev O (i : Fin A.size) := (A.opens i).val

variable [CharZero (AlgebraicClosure z.asIdeal.ResidueField)]

/-- The actual original stable family satisfies eventual positive
exactness at this geometric prime from the two exact normalized
comparisons on its actual direct geometric fibre. -/
theorem exists_actualStablePrimeGeometricOrderedCech_positiveExact_of_normalizedComparisons
    {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent (G F z).prestable.curve)
    (hRange : 2 < 2 * g + n)
    (hCanonical : ActualStableNormalizedCanonicalConductorComparison (G F z) e)
    (hLog : ActualStableNormalizedLogarithmicSpecialDivisorComparison (G F z) e) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      actualOrderedCechPositiveExact
        (actualRankOnePrimeGeometricOrderedCech F.prestable.projection (O F A)
          A.frame A.covers z d) := by
  obtain ⟨m, hm⟩ :=
    exists_actualStableGeometricLogarithmicOrderedCech_positiveExact_of_normalizedComparisons
      (G F z) e (actualStablePrimeGeometricInheritedFrames F A z) hRange hCanonical hLog
  exact ⟨m, fun d hd => actualStablePrimeGeometricOrderedCech_positiveExact_of_inheritedFrames
    F A z d (hm d hd)⟩

end WP.AlgebraicGeometry.MarkedCurves
