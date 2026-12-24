import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! Cartesian comparison of an original reduced closed immersion along an ambient automorphism. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The literal reduced closed immersion has a Cartesian comparison with
itself under an original ambient isomorphism preserving its closed range. -/
theorem actualReducedClosedSubschemeIsoTransport_exists {X Y : Scheme.{0}}
    [IsReduced X] (f : X ⟶ Y) [IsClosedImmersion f] (e : Y ≅ Y)
    (h : Set.range f = Set.range (f ≫ e.hom)) :
    ∃ g : X ≅ X, IsPullback g.hom f f e.hom := by
  obtain ⟨g, hg⟩ := reducedClosedImmersion_exists_iso_of_range_eq (f ≫ e.hom) f h.symm
  exact ⟨g, IsPullback.of_horiz_isIso ⟨hg⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
