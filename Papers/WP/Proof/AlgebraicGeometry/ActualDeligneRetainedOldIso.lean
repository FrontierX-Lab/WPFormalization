import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedOldTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoNatural

/-! The old marking isomorphism and the induced square on the logarithmic line. -/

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


variable (a : G ⟶ F)
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

def oldHom : kept G j k ⟶ kept F j h where
  iso := a.iso
  hom_over := a.hom_over
  marks i := a.marks (j.succAbove i)

private theorem commutes {m : ℕ}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m}
    (b : J ⟶ H) :
    (actualStableMarkingIdealModule_familyIso (F := H) (H := J) b).hom ≫
      inclusion (actualStableMarkingDivisorIdeal J).subschemeι =
      (Scheme.Modules.pullback b.iso.hom).map
        (inclusion (actualStableMarkingDivisorIdeal H).subschemeι) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso b.iso.hom).hom :=
  beta_inclusion _ _ _ _ _

private theorem transport_iso {m : ℕ}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g m}
    (b : J ⟶ H) :
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := H) (H := J) b).hom =
      transport b.iso.hom (actualStableMarkingIdealModule_familyIso (F := H) (H := J) b)
        (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := H) (H := J) b) := rfl

theorem inclusionLine_familyIso :
    (Scheme.Modules.pullback a.iso.hom).map (addition F j h) ≫
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a).hom =
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := kept F j h) (H := kept G j k) (oldHom j h k a)).hom ≫ addition G j k :=
  add_square j F h G k (K F) (K G) a.iso.hom
    (actualStableMarkingIdealModule_familyIso (F := F) (H := G) a)
    (actualStableMarkingIdealModule_familyIso (F := kept F j h) (H := kept G j k) (oldHom j h k a))
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := G) a)
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase
      (F := kept F j h) (H := kept G j k) (oldHom j h k a))
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a).hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := kept F j h) (H := kept G j k) (oldHom j h k a)).hom
    (commutes a) (commutes (oldHom j h k a)) rfl
    (transport_iso a) (transport_iso (oldHom j h k a))


variable (e : F ≅ G)

def oldIso : kept F j h ≅ kept G j k := (asIso (oldHom j h k e.inv)).symm

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
