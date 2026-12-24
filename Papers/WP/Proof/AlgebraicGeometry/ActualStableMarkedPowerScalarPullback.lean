import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections

/-! Scalars in the original graded section ring under the marked pullback. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

/-- Pulling a scalar to a new affine base and applying a marked isomorphism
gives the scalar of the new base in the target section ring. -/
@[elab_without_expected_type]
theorem actualStableMarkedPowerPullback_algebraMap
    {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (k : R →+* T)
    {H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (a : cartesianStableFamily F (Spec.map (CommRingCat.ofHom k)) ≅ H) (x : R) :
    forward a (pull F (Spec.map (CommRingCat.ofHom k)) (algebraMap R (ringOf F) x)) =
      algebraMap T (ringOf H) (k x) := by
  rw [pull_algebraMap F k x, forward_commutes a (k x)]

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
