import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusBaseChange

/-! The actual fieldwise open for forgetting the single original mark represents
the stable tests, naturally in the test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g : ℕ} (F : StableMarkedCurveFamily S g 1)

private abbrev U (hOpen : IsOpen (actualForgetOnlyMarkStableLocus F)) : S.Opens :=
  ⟨actualForgetOnlyMarkStableLocus F, hOpen⟩

private abbrev tests (T : Scheme.{0}) :=
  {a : T ⟶ S // HasFiniteGeometricAutomorphisms
    (actualPointedPrestableForgetLast (n := 0) (cartesianStableFamily F a).prestable)}

private theorem range_open (hOpen : IsOpen (actualForgetOnlyMarkStableLocus F)) :
    Set.range (U F hOpen).ι = actualForgetOnlyMarkStableLocus F := by
  change Set.range (U F hOpen).ι = ((U F hOpen) : Set S)
  rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]

/-- Each stable test on the actual family factors uniquely through its fieldwise
stable locus once the locus is open. -/
def actualForgetOnlyMarkStableLocus_testEquiv
    (hOpen : IsOpen (actualForgetOnlyMarkStableLocus F)) :
    (T ⟶ (U F hOpen).toScheme) ≃ tests F T where
  toFun b := ⟨b ≫ (U F hOpen).ι,
    (actualForgetOnlyMark_geometricAutomorphisms_iff_range F _).mpr <| by
      rw [← range_open F hOpen]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, rfl⟩⟩
  invFun a := IsOpenImmersion.lift (U F hOpen).ι a.val (by
    rw [range_open F hOpen]
    exact (actualForgetOnlyMark_geometricAutomorphisms_iff_range F _).mp a.property)
  left_inv b := by
    apply (cancel_mono (U F hOpen).ι).mp
    exact IsOpenImmersion.lift_fac _ _ _
  right_inv a := Subtype.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Pull back a stable test to the same original family along a genuine test morphism. -/
def actualForgetOnlyMarkStableLocus_testMap {W : Scheme.{0}} (k : W ⟶ T)
    (a : tests F T) : tests F W :=
  ⟨k ≫ a.val, (actualForgetOnlyMark_geometricAutomorphisms_iff_range F _).mpr (by
    have h := (actualForgetOnlyMark_geometricAutomorphisms_iff_range F a.val).mp a.property
    rintro _ ⟨z, rfl⟩
    exact h ⟨k z, rfl⟩)⟩

/-- The equivalence identifies precomposition on maps into the actual stable
open with precomposition on the actual stable tests. -/
theorem actualForgetOnlyMarkStableLocus_testEquiv_natural
    (hOpen : IsOpen (actualForgetOnlyMarkStableLocus F))
    {W : Scheme.{0}} (k : W ⟶ T) (b : T ⟶ (U F hOpen).toScheme) :
    actualForgetOnlyMarkStableLocus_testEquiv F hOpen (k ≫ b) =
      actualForgetOnlyMarkStableLocus_testMap F k
        (actualForgetOnlyMarkStableLocus_testEquiv F hOpen b) :=
  Subtype.ext (Category.assoc k b (U F hOpen).ι)

/-- The canonical lifts to the actual stable open are natural as well. -/
theorem actualForgetOnlyMarkStableLocus_testEquiv_symm_natural
    (hOpen : IsOpen (actualForgetOnlyMarkStableLocus F))
    {W : Scheme.{0}} (k : W ⟶ T) (a : tests F T) :
    (actualForgetOnlyMarkStableLocus_testEquiv (T := W) F hOpen).symm
        (actualForgetOnlyMarkStableLocus_testMap F k a) =
      k ≫ (actualForgetOnlyMarkStableLocus_testEquiv (T := T) F hOpen).symm a := by
  let E := actualForgetOnlyMarkStableLocus_testEquiv (T := W) F hOpen
  apply E.injective
  change E (E.symm _) = actualForgetOnlyMarkStableLocus_testEquiv F hOpen (k ≫ _)
  rw [Equiv.apply_symm_apply, actualForgetOnlyMarkStableLocus_testEquiv_natural,
    Equiv.apply_symm_apply]

end WP.AlgebraicGeometry.MarkedCurves
