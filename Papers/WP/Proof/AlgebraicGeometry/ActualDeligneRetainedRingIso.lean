import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedOldIso
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedRingSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshRingNatural

/-! Old columns commute with arbitrary isomorphisms of the marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (j : Fin (n + 1))
    {F G : StableMarkedCurveFamily (pt R) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))


variable (e : F ≅ G)

theorem iso_square :
    Square (raiseSection F j h).toRingHom (forward (oldIso j h k e)) (forward e)
      (raiseSection G j k).toRingHom :=
  compare_square j F h G k e.inv.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := kept F j h) (H := kept G j k) (oldHom j h k e.inv))
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) e.inv)
    (inclusionLine_familyIso j h k e.inv)

theorem raise_forward (x : ringOf (kept F j h)) :
    raiseSection G j k (forward (oldIso j h k e) x) = forward e (raiseSection F j h x) :=
  Square.at_alg (raiseSection F j h) (raiseSection G j k) (iso_square j h k e) x

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
