import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueNatural

/-! Actual marked isomorphisms preserve the canonical residue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison Sections

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "I" => actualStableMarkingIdealModule
local notation "d" => Adjunction.marked
local notation "s₀" => Adjunction.scalarEnd
local notation "i" => Fin.last n

namespace Transport

variable {F h G k}

def PreservesResidue (a : Transport F h G k)
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (he : last G ≫ a.f = t ≫ last F) : Prop :=
  induced (last F) (last G) a.f t he a.now.hom ≫ (residueUnit G k).hom =
    (Scheme.Modules.pullback t).map (residueUnit F h).hom ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso t).hom

theorem of_maps (p : Transport F h G k)
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) (e : last G ≫ p.f = t ≫ last F)
    (a : (Scheme.Modules.pullback p.f).obj (I F) ≅ I G)
    (b : (Scheme.Modules.pullback p.f).obj (K F) ≅ K G)
    (ha : a.hom ≫ inclusion (full G) = (Scheme.Modules.pullback p.f).map (inclusion (full F)) ≫
      (WP.Geometry.GlobalConormal.unitPullbackIso p.f).hom)
    (hb : conormalMap (last F) (last G) p.f t e ≫ (d G i).hom =
      (Scheme.Modules.pullback t).map (d F i).hom ≫ induced (last F) (last G) p.f t e b.hom)
    (hc : p.now.hom = transport p.f a b) :
    p.PreservesResidue t e :=
  residue_natural F h G k p.f t e a b p.now ha hb hc

end Transport

theorem alongIso_residue {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms
    (actualPrestableSelectedMarks Fin.castSuccEmb F))
    {H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (l : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb H))
    (e : F ≅ H) :
    (alongIso h l e).PreservesResidue (𝟙 _) ((e.inv.marks i).trans (Category.id_comp _).symm) :=
  Transport.of_maps (alongIso h l e) (𝟙 _) ((e.inv.marks i).trans (Category.id_comp _).symm)
    (actualStableMarkingIdealModule_familyIso (F := F) (H := H) e.inv)
    (actualStableCanonicalModuleLine_familyIso_arbitraryBase (F := F) (H := H) e.inv)
    (beta_inclusion _ _ _ _ _) (Adjunction.family i e.inv) rfl

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
