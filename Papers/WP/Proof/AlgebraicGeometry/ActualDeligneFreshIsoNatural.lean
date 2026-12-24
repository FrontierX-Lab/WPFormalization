import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTransportSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLogarithmic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase

/-! Naturality of the actual logarithmic inclusion under a marked family isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (a : G ⟶ F)

local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

def oldHom : old G k ⟶ old F h where
  iso := a.iso
  hom_over := a.hom_over
  marks i := a.marks i.castSucc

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
    (Scheme.Modules.pullback a.iso.hom).map (inclusionLine F h) ≫
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a).hom =
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := old F h) (H := old G k) (oldHom h k a)).hom ≫ inclusionLine G k :=
  add_square F h G k (K F) (K G) a.iso.hom
    (actualStableMarkingIdealModule_familyIso (F := F) (H := G) a)
    (actualStableMarkingIdealModule_familyIso (F := old F h) (H := old G k) (oldHom h k a))
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := G) a)
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase
      (F := old F h) (H := old G k) (oldHom h k a))
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a).hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
      (F := old F h) (H := old G k) (oldHom h k a)).hom
    (commutes a) (commutes (oldHom h k a)) rfl
    (transport_iso a) (transport_iso (oldHom h k a))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
