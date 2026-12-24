import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveFlat

/-! Flatness of the original projective cubic over any coefficient ring. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

/-- The projective family is flat over every commutative coefficient ring. -/
theorem toBase_flat_allRings (R : Type*) [CommRing R] (A B : R) : Flat (toBase R A B) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · let : Subsingleton R := hR
    apply Flat.of_stalkMap
    intro x
    have hEmpty : IsEmpty (PrimeSpectrum R) := inferInstance
    exact (hEmpty.false (toBase R A B x)).elim
  · let : Nontrivial R := hR
    exact toBase_flat R A B

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
