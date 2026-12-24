import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicFamilyIsoBaseChange

/-! The actual stable logarithmic comparison respects the Cartesian
square of the original marked-family isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  {g n : ℕ} {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R))

private abbrev F' := cartesianStableFamily F f
private abbrev H' := cartesianStableFamily H f
private abbrev pF := pullback.fst F.prestable.projection f
private abbrev pH := pullback.fst H.prestable.projection f

variable
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (a' : MarkedFamilyIso (H' (H := H) f).prestable.projection (F' (F := F) f).prestable.projection
    (H' (H := H) f).prestable.marks (F' (F := F) f).prestable.marks)
  (ha : a'.iso.hom ≫ pF (F := F) f = pH (H := H) f ≫ a.iso.hom)

set_option maxHeartbeats 850000 in
-- Apply the two genuine Cartesian squares of the marking ideal and canonical sheaf.
/-- The actual stable logarithmic line comparisons commute around the
Cartesian square of an exact original marked-family isomorphism. -/
theorem actualStableCanonicalLogarithmicLine_familyIso_baseChange :
    (inverseImagePathIso a.iso.hom (pH (H := H) f) (pF (F := F) f) a'.iso.hom ha).app
        (actualStableCanonicalLogarithmicLine F) ≪≫
      (Scheme.Modules.pullback (pH (H := H) f)).mapIso
        (actualStableCanonicalLogarithmicLine_familyIso a) ≪≫
        actualStableCanonicalLogarithmicLine_baseChangeIso H f =
    (Scheme.Modules.pullback a'.iso.hom).mapIso
      (actualStableCanonicalLogarithmicLine_baseChangeIso F f) ≪≫
      actualStableCanonicalLogarithmicLine_familyIso a' :=
  actualStableMarkedLogarithmicTwist_familyIso_baseChange f a a' ha
    (actualStableCanonicalModuleLine_familyIso a)
    (actualStableCanonicalModuleLine_baseChangeIso H f)
    (actualStableCanonicalModuleLine_baseChangeIso F f)
    (actualStableCanonicalModuleLine_familyIso a')
    (actualStableCanonicalModuleLine_familyIso_baseChange f a a' ha)

end WP.AlgebraicGeometry.MarkedCurves
